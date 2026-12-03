-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ArrayEventBank.lean
-- Count-parametric independent clock/reset domains for typed array storage.
--
-- 2026 December 3
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.FourStateRegions
import Rohd.Spec.ArrayMap

namespace Rohd.Spec.ArrayEventBank

structure State (count w : Nat) where
  clocks : LV count
  resets : LV count
  data : LV (count * w)

structure Input (count w : Nat) where
  clocks : LV count
  resets : LV count
  enables : LV count
  data : LV (count * w)
  resetValues : LV (count * w)

def stateAt (s : State count w) (i : Fin count) : FourAsync.State w :=
  ⟨LV.extract i.val 1 s.clocks, LV.extract i.val 1 s.resets,
    LV.extract (i.val * w) w s.data⟩

def inputAt (activeLow : Bool) (input : Input count w) (i : Fin count) :
    FourAsync.Input w :=
  ⟨LV.extract i.val 1 input.clocks,
    ⟨LV.extract (i.val * w) w input.data, LV.extract i.val 1 input.enables,
      LV.extract i.val 1 (if activeLow then LV.not input.resets else input.resets),
      LV.extract (i.val * w) w input.resetValues⟩⟩

def elementNext (asynchronous : Bool) (s : FourAsync.State w) (i : FourAsync.Input w) :
    FourAsync.State w :=
  if asynchronous then FourAsync.rtlNext true s i
  else
    let next := FourEvent.rtlNext true ⟨s.clock, s.value⟩ ⟨i.clock, i.sample⟩
    ⟨i.clock, i.sample.reset, next.value⟩

def next (asynchronous activeLow : Bool) (s : State count w) (input : Input count w) :
    State count w :=
  let fields := fun i => (elementNext asynchronous (stateAt s i) (inputAt activeLow input i)).value
  ⟨input.clocks, if activeLow then LV.not input.resets else input.resets,
    ⟨packFields w count (fun i => (fields i).val),
      packFields w count (fun i => (fields i).inv)⟩⟩

theorem next_at (asynchronous activeLow : Bool) (s : State count w)
    (input : Input count w) (i : Fin count) :
    stateAt (next asynchronous activeLow s input) i =
      elementNext asynchronous (stateAt s i) (inputAt activeLow input i) := by
  have clocks : (elementNext asynchronous (stateAt s i) (inputAt activeLow input i)).clock =
      LV.extract i.val 1 input.clocks := by
    cases asynchronous <;> rfl
  have resets : (elementNext asynchronous (stateAt s i) (inputAt activeLow input i)).reset =
      LV.extract i.val 1 (if activeLow then LV.not input.resets else input.resets) := by
    cases asynchronous <;> rfl
  have payload :
      LV.extract (i.val * w) w (next asynchronous activeLow s input).data =
        (elementNext asynchronous (stateAt s i) (inputAt activeLow input i)).value := by
    apply LV.ext <;>
      simp only [next, LV.extract, ← unpackFields_at, unpack_packFields]
  change FourAsync.State.mk (LV.extract i.val 1 input.clocks)
    (LV.extract i.val 1 (if activeLow then LV.not input.resets else input.resets))
    (LV.extract (i.val * w) w (next asynchronous activeLow s input).data) = _
  rw [payload, ← clocks, ← resets]

theorem run_at (asynchronous activeLow : Bool) (s : State count w)
    (events : List (Input count w)) (i : Fin count) :
    stateAt (events.foldl (next asynchronous activeLow) s) i =
      events.foldl (fun state input => elementNext asynchronous state (inputAt activeLow input i))
        (stateAt s i) :=
  runState_refines _ _ (fun state => stateAt state i)
    (fun state input => next_at asynchronous activeLow state input i) s events

end Rohd.Spec.ArrayEventBank
