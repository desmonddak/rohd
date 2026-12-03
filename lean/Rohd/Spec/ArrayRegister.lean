-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ArrayRegister.lean
-- Payload transport through resettable register event histories.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.ArrayAlgebra
import Rohd.Spec.FourPipeline

namespace Rohd.Spec.ArrayRegister

theorem sampled_map (f : BitVec w → BitVec v) (q data resetValue : BitVec w)
    (enable reset : BitVec 1) :
    f (registerNext q data enable reset resetValue) =
      registerNext (f q) (f data) enable reset (f resetValue) := by
  simp only [registerNext, apply_ite f]

def mapState (f : LV w → LV v) (s : FourAsync.State w) : FourAsync.State v :=
  ⟨s.clock, s.reset, f s.value⟩

def mapInput (f : LV w → LV v) (i : FourEvent.Input w) : FourEvent.Input v :=
  ⟨i.clock, ⟨f i.sample.data, i.sample.enable, i.sample.reset, f i.sample.resetValue⟩⟩

/-- RTL conditionals select a payload or hold it; they do not inject poison. -/
theorem rtl_next_map (f : LV w → LV v) (asynchronous rising : Bool)
    (s : FourAsync.State w) (i : FourEvent.Input w) :
    mapState f (FourPipeline.stageNext true asynchronous rising s i) =
      FourPipeline.stageNext true asynchronous rising (mapState f s) (mapInput f i) := by
  cases asynchronous <;>
    simp [mapState, mapInput, FourPipeline.stageNext, FourAsync.rtlNext,
      FourAsync.triggered, FourEvent.rtlNext, FourRegister.rtlNext, FourRegister.tree,
      IfTree.rtl, apply_ite f]

/-- This detects executed poison, not unknown payloads or unreached controls. -/
def poisons (asynchronous rising : Bool) (s : FourAsync.State w)
    (i : FourEvent.Input w) : Bool :=
  if asynchronous then
    if s.clock = i.clock ∧ s.reset = i.sample.reset then false
    else if FourAsync.triggersKnown s i then
      FourAsync.triggered rising s i && !FourRegister.controlsKnown i.sample
    else true
  else
    if s.clock = i.clock then false
    else if s.clock.known && i.clock.known then
      LV.edge rising s.clock i.clock && !FourRegister.controlsKnown i.sample
    else true

theorem sampled_rohd_map_iff (f : LV w → LV v) (q : LV w)
    (i : FourRegister.Input w) :
    f (FourRegister.rohdNext q i) =
        FourRegister.rohdNext (f q) ⟨f i.data, i.enable, i.reset, f i.resetValue⟩ ↔
      FourRegister.controlsKnown i = true ∨ f (LV.allX w) = LV.allX v := by
  cases hr : i.reset.known <;> cases ht : LV.isTrue i.reset <;>
    cases he : i.enable.known <;> cases hu : LV.isTrue i.enable <;>
    simp [FourRegister.rohdNext, FourRegister.tree, FourRegister.controlsKnown,
      IfTree.rohd, hr, ht, he, hu]

/-- An exact one-event region, assuming corresponding old states and inputs. -/
theorem next_map_iff (f : LV w → LV v) (rtl asynchronous rising : Bool)
    (s : FourAsync.State w) (i : FourEvent.Input w) :
    mapState f (FourPipeline.stageNext rtl asynchronous rising s i) =
        FourPipeline.stageNext rtl asynchronous rising (mapState f s) (mapInput f i) ↔
      rtl = true ∨ poisons asynchronous rising s i = false ∨ f (LV.allX w) = LV.allX v := by
  cases rtl
  · cases asynchronous
    · by_cases held : s.clock = i.clock
      · simp [poisons, FourPipeline.stageNext, FourEvent.rohdNext, mapState, mapInput, held]
      · cases hk : s.clock.known && i.clock.known <;>
          cases he : LV.edge rising s.clock i.clock <;>
          simp [poisons, FourPipeline.stageNext, FourEvent.rohdNext, mapState, mapInput,
            held, hk, he, sampled_rohd_map_iff]
    · by_cases held : s.clock = i.clock ∧ s.reset = i.sample.reset
      · simp [poisons, FourPipeline.stageNext, FourAsync.rohdNext, mapState, mapInput, held]
      · cases hk : s.clock.known && i.clock.known && s.reset.known && i.sample.reset.known <;>
          cases he : LV.edge rising s.clock i.clock || LV.edge true s.reset i.sample.reset <;>
          simp [poisons, FourPipeline.stageNext, FourAsync.rohdNext,
            FourAsync.triggersKnown, FourAsync.triggered, mapState, mapInput,
            held, hk, he, sampled_rohd_map_iff]
  · simp [rtl_next_map]

theorem rtl_run_map (f : LV w → LV v) (asynchronous rising : Bool)
    (s : FourAsync.State w) (events : List (FourEvent.Input w)) :
    mapState f (events.foldl (FourPipeline.stageNext true asynchronous rising) s) =
      events.foldl (fun state i => FourPipeline.stageNext true asynchronous rising state
        (mapInput f i)) (mapState f s) :=
  runState_refines _ _ _ (rtl_next_map f asynchronous rising) s events

/-- Payloads may be X/Z; safety excludes only poison executed by an event. -/
def SafeHistory (asynchronous rising : Bool) (s : FourAsync.State w) :
    List (FourEvent.Input w) → Prop
  | [] => True
  | i :: rest => poisons asynchronous rising s i = false ∧
      SafeHistory asynchronous rising (FourPipeline.stageNext false asynchronous rising s i) rest

theorem run_map_safe (f : LV w → LV v) (asynchronous rising : Bool)
    (s : FourAsync.State w) (events : List (FourEvent.Input w))
    (safe : SafeHistory asynchronous rising s events) :
    mapState f (events.foldl (FourPipeline.stageNext false asynchronous rising) s) =
      events.foldl (fun state i => FourPipeline.stageNext false asynchronous rising state
        (mapInput f i)) (mapState f s) := by
  induction events generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rcases safe with ⟨hi, hr⟩
    rw [List.foldl_cons, List.foldl_cons, ih _ hr]
    rw [(next_map_iff f false asynchronous rising s i).mpr (Or.inr (Or.inl hi))]

/-- ROHD poison must be transported as poison; reset payloads are transformed too. -/
theorem next_map (f : LV w → LV v) (strict : f (LV.allX w) = LV.allX v)
    (rtl asynchronous rising : Bool) (s : FourAsync.State w) (i : FourEvent.Input w) :
    mapState f (FourPipeline.stageNext rtl asynchronous rising s i) =
      FourPipeline.stageNext rtl asynchronous rising (mapState f s) (mapInput f i) := by
  cases rtl <;> cases asynchronous <;>
    simp [mapState, mapInput, FourPipeline.stageNext,
      FourAsync.rtlNext, FourAsync.rohdNext, FourAsync.triggered, FourAsync.triggersKnown,
      FourEvent.rtlNext, FourEvent.rohdNext, FourRegister.rtlNext, FourRegister.rohdNext,
      FourRegister.tree, IfTree.rtl, IfTree.rohd, apply_ite f, strict]

theorem run_map (f : LV w → LV v) (strict : f (LV.allX w) = LV.allX v)
    (rtl asynchronous rising : Bool) (s : FourAsync.State w)
    (events : List (FourEvent.Input w)) :
    mapState f (events.foldl (FourPipeline.stageNext rtl asynchronous rising) s) =
      events.foldl (fun state i =>
        FourPipeline.stageNext rtl asynchronous rising state (mapInput f i)) (mapState f s) :=
  runState_refines _ _ _ (next_map f strict rtl asynchronous rising) s events

/-- Normalize trigger histories, assert reset at a held clock, then sample it. -/
def recover (rtl asynchronous rising : Bool) (s : FourAsync.State w)
    (resetValue : LV w) : FourAsync.State w :=
  let sample (asserted clocked : Bool) : FourEvent.Input w :=
    ⟨LV.ofBV (if clocked = rising then 1#1 else 0#1),
      ⟨LV.allX w, LV.allX 1, LV.ofBV (if asserted then 1#1 else 0#1), resetValue⟩⟩
  let normalized := FourPipeline.stageNext rtl asynchronous rising s (sample false false)
  let asserted := FourPipeline.stageNext rtl asynchronous rising normalized (sample true false)
  FourPipeline.stageNext rtl asynchronous rising asserted (sample true true)

theorem recover_eq (rtl asynchronous rising : Bool) (s : FourAsync.State w) (value : LV w) :
    recover rtl asynchronous rising s value =
      ⟨LV.ofBV (if rising then 1#1 else 0#1),
        LV.ofBV (if asynchronous then 1#1 else 0#1), value⟩ := by
  cases rtl <;> cases asynchronous <;> cases rising <;>
    simp [recover, FourPipeline.stageNext, FourAsync.rtlNext, FourAsync.rohdNext,
      FourAsync.triggered, FourAsync.triggersKnown, FourEvent.rtlNext, FourEvent.rohdNext,
      FourRegister.rtlNext, FourRegister.rohdNext, FourRegister.tree, IfTree.rtl, IfTree.rohd,
      LV.edge_known, LV.isTrue]

theorem rtl_run_after_recovery (f : LV w → LV v) (asynchronous rising : Bool)
    (s : FourAsync.State w) (t : FourAsync.State v) (value : LV w)
    (events : List (FourEvent.Input w)) :
    mapState f (events.foldl (FourPipeline.stageNext true asynchronous rising)
        (recover true asynchronous rising s value)) =
      events.foldl (fun state i => FourPipeline.stageNext true asynchronous rising state
        (mapInput f i)) (recover true asynchronous rising t (f value)) := by
  rw [rtl_run_map]
  simp only [recover_eq, mapState]

theorem run_safe_after_recovery (f : LV w → LV v) (asynchronous rising : Bool)
    (s : FourAsync.State w) (t : FourAsync.State v) (value : LV w)
    (events : List (FourEvent.Input w))
    (safe : SafeHistory asynchronous rising (recover false asynchronous rising s value) events) :
    mapState f (events.foldl (FourPipeline.stageNext false asynchronous rising)
        (recover false asynchronous rising s value)) =
      events.foldl (fun state i => FourPipeline.stageNext false asynchronous rising state
        (mapInput f i)) (recover false asynchronous rising t (f value)) := by
  rw [run_map_safe f asynchronous rising _ _ safe]
  simp only [recover_eq, mapState]

/-- Reset establishes correspondence even when the two initial payloads differ. -/
theorem run_after_recovery (f : LV w → LV v) (strict : f (LV.allX w) = LV.allX v)
    (rtl asynchronous rising : Bool) (s : FourAsync.State w) (t : FourAsync.State v)
    (value : LV w) (events : List (FourEvent.Input w)) :
    mapState f (events.foldl (FourPipeline.stageNext rtl asynchronous rising)
        (recover rtl asynchronous rising s value)) =
      events.foldl (fun state i => FourPipeline.stageNext rtl asynchronous rising state
        (mapInput f i)) (recover rtl asynchronous rising t (f value)) := by
  rw [run_map f strict]
  simp only [recover_eq, mapState]

theorem transpose_zero :
    transposeFields (w := w) rows cols 0#(rows * (cols * w)) = 0#(cols * (rows * w)) := by
  apply matrixFields_ext
  intro c r
  rw [transposeFields_at]
  simp [unpackFields_at]

theorem transpose_ones :
    transposeFields (w := w) rows cols (BitVec.allOnes (rows * (cols * w))) =
      BitVec.allOnes (cols * (rows * w)) := by
  apply matrixFields_ext
  intro c r
  rw [transposeFields_at]
  simp only [unpackFields_at]
  rw [extract_allOnes _ _ _ (field_extent r (cols * w)),
    extract_allOnes _ _ _ (field_extent c w),
    extract_allOnes _ _ _ (field_extent c (rows * w)),
    extract_allOnes _ _ _ (field_extent r w)]

theorem transpose_allX :
    transposeFieldsFour (w := w) rows cols (LV.allX (rows * (cols * w))) =
      LV.allX (cols * (rows * w)) := by
  apply LV.ext <;> simp only [transposeFieldsFour, LV.allX, transpose_zero, transpose_ones]

theorem transpose_next (rtl asynchronous rising : Bool)
    (s : FourAsync.State (rows * (cols * w)))
    (i : FourEvent.Input (rows * (cols * w))) :
    mapState (transposeFieldsFour rows cols) (FourPipeline.stageNext rtl asynchronous rising s i) =
      FourPipeline.stageNext rtl asynchronous rising
        (mapState (transposeFieldsFour rows cols) s) (mapInput (transposeFieldsFour rows cols) i) :=
  next_map _ transpose_allX rtl asynchronous rising s i

theorem transpose_run (rtl asynchronous rising : Bool)
    (s : FourAsync.State (rows * (cols * w)))
    (events : List (FourEvent.Input (rows * (cols * w)))) :
    mapState (transposeFieldsFour rows cols)
        (events.foldl (FourPipeline.stageNext rtl asynchronous rising) s) =
      events.foldl (fun state i => FourPipeline.stageNext rtl asynchronous rising state
        (mapInput (transposeFieldsFour rows cols) i)) (mapState (transposeFieldsFour rows cols) s) :=
  run_map _ transpose_allX rtl asynchronous rising s events

theorem matrixMap_next (f : LV w → LV w) (strict : f (LV.allX w) = LV.allX w)
    (rtl asynchronous rising : Bool) (s : FourAsync.State (rows * (cols * w)))
    (i : FourEvent.Input (rows * (cols * w))) :
    mapState (matrixMapFour rows cols f) (FourPipeline.stageNext rtl asynchronous rising s i) =
      FourPipeline.stageNext rtl asynchronous rising (mapState (matrixMapFour rows cols f) s)
        (mapInput (matrixMapFour rows cols f) i) :=
  next_map _ (matrixMapFour_allX f strict) rtl asynchronous rising s i

theorem matrixMap_run (f : LV w → LV w) (strict : f (LV.allX w) = LV.allX w)
    (rtl asynchronous rising : Bool) (s : FourAsync.State (rows * (cols * w)))
    (events : List (FourEvent.Input (rows * (cols * w)))) :
    mapState (matrixMapFour rows cols f)
        (events.foldl (FourPipeline.stageNext rtl asynchronous rising) s) =
      events.foldl (fun state i => FourPipeline.stageNext rtl asynchronous rising state
        (mapInput (matrixMapFour rows cols f) i)) (mapState (matrixMapFour rows cols f) s) :=
  run_map _ (matrixMapFour_allX f strict) rtl asynchronous rising s events

end Rohd.Spec.ArrayRegister
