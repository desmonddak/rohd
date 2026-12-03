-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- FourPipeline.lean
-- Four-state, independently clocked pipeline composition.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.FourStateRegions
import Rohd.Spec.Sequential

namespace Rohd.Spec.FourPipeline

abbrev State (depth w : Nat) := Fin depth → FourAsync.State w

structure Control (w : Nat) where
  clock : LV 1
  reset : LV 1
  enable : LV 1
  resetValue : LV w

structure Input (depth w : Nat) where
  data : LV w
  controls : Fin depth → Control w

def Control.sample (c : Control w) (data : LV w) : FourEvent.Input w :=
  ⟨c.clock, ⟨data, c.enable, c.reset, c.resetValue⟩⟩

def Control.known (c : Control w) : Bool :=
  c.reset.known && if LV.isTrue c.reset then true else c.enable.known

def safe (i : Input depth w) : Prop :=
  ∀ k, (i.controls k).clock.known = true ∧ (i.controls k).known = true

def historiesKnown (s : State depth w) : Prop :=
  ∀ k, (s k).clock.known = true ∧ (s k).reset.known = true

/-- Synchronous stages have no reset-trigger history; its unused slot is zero. -/
def stageNext (rtl asynchronous rising : Bool) (s : FourAsync.State w)
    (i : FourEvent.Input w) : FourAsync.State w :=
  if asynchronous then
    if rtl then FourAsync.rtlNext rising s i else FourAsync.rohdNext rising s i
  else
    let t := if rtl then FourEvent.rtlNext rising ⟨s.clock, s.value⟩ i
      else FourEvent.rohdNext rising ⟨s.clock, s.value⟩ i
    ⟨t.clock, LV.ofBV 0#1, t.value⟩

def predecessor (s : State depth w) (data : LV w) (k : Fin depth) : LV w :=
  if h : k.val = 0 then data else (s ⟨k.val - 1, by omega⟩).value

/-- All stages sample the old state, even on coincident edges. -/
def next (rtl : Bool) (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w)
    (i : Input depth w) : State depth w :=
  fun k => stageNext rtl (asynchronous k) (rising k) (s k)
    ((i.controls k).sample (fs k (predecessor s i.data k)))

theorem held (rtl : Bool) (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w)
    (i : Input depth w) (k : Fin depth)
    (hc : (s k).clock = (i.controls k).clock)
    (hr : (s k).reset = (i.controls k).reset) :
    (next rtl fs rising asynchronous s i k).value = (s k).value := by
  cases rtl <;> cases ha : asynchronous k <;>
    simp [next, stageNext, ha, FourAsync.rtlNext, FourAsync.rohdNext,
      FourAsync.triggered, FourEvent.rtlNext, FourEvent.rohdNext, Control.sample, hc, hr]

theorem rohd_invalid (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w)
    (i : Input depth w) (k : Fin depth)
    (hc : (s k).clock ≠ (i.controls k).clock)
    (hk : ((s k).clock.known && (i.controls k).clock.known) = false) :
    (next false fs rising asynchronous s i k).value = LV.allX w := by
  cases ha : asynchronous k
  · simp only [next, stageNext, ha, Bool.false_eq_true, ↓reduceIte]
    exact FourEvent.rohd_invalid (rising k) ⟨(s k).clock, (s k).value⟩
      ((i.controls k).sample (fs k (predecessor s i.data k))) hc hk
  · simp only [next, stageNext, ha, ↓reduceIte]
    apply FourAsync.rohd_invalid
    · exact fun h => hc h.1
    · simp [FourAsync.triggersKnown, Control.sample, hk]

theorem stage_agrees (asynchronous rising : Bool) (s : FourAsync.State w)
    (i : FourEvent.Input w) (hc : s.clock.known = true)
    (hr : s.reset.known = true) (hi : i.clock.known = true)
    (hs : FourRegister.controlsKnown i.sample = true) :
    stageNext true asynchronous rising s i = stageNext false asynchronous rising s i := by
  have hir : i.sample.reset.known = true := by
    cases h : i.sample.reset.known <;> simp_all [FourRegister.controlsKnown]
  cases asynchronous
  · simp only [stageNext, Bool.false_eq_true, ↓reduceIte]
    rw [FourEvent.next_agrees rising ⟨s.clock, s.value⟩ i (by simp [hc, hi]) hs]
  · exact FourAsync.next_agrees rising s i
      (by simp [FourAsync.triggersKnown, hc, hr, hi, hir]) hs

theorem next_agrees (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w) (i : Input depth w)
    (hh : historiesKnown s) (hs : safe i) :
    next true fs rising asynchronous s i = next false fs rising asynchronous s i := by
  funext k
  exact stage_agrees _ _ _ _ (hh k).1 (hh k).2 (hs k).1
    (hs k).2

theorem histories_next (rtl : Bool) (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w) (i : Input depth w)
    (hs : safe i) : historiesKnown (next rtl fs rising asynchronous s i) := by
  intro k
  have hr : (i.controls k).reset.known = true := by
    have h := (hs k).2
    cases he : (i.controls k).reset.known <;> simp_all [Control.known]
  cases rtl <;> cases ha : asynchronous k <;>
    simp [next, stageNext, ha, FourAsync.rtlNext, FourAsync.rohdNext,
      FourEvent.rtlNext, FourEvent.rohdNext, Control.sample, (hs k).1, hr]

theorem runs_agree (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w)
    (events : List (Input depth w)) (hh : historiesKnown s)
    (hs : ∀ i ∈ events, safe i) :
    events.foldl (next true fs rising asynchronous) s =
      events.foldl (next false fs rising asynchronous) s := by
  induction events generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have hi := hs i (by simp)
    have he := next_agrees fs rising asynchronous s i hh hi
    simpa only [List.foldl_cons, he] using ih (next false fs rising asynchronous s i)
      (histories_next false fs rising asynchronous s i hi)
      (fun j hj => hs j (by simp [hj]))

def resetInput (rising : Fin depth → Bool) (values : Fin depth → LV w)
    (asserted clocked : Bool) (data : LV w) : Input depth w :=
  ⟨data, fun k => ⟨LV.ofBV (if clocked = rising k then 1#1 else 0#1),
    LV.ofBV (if asserted then 1#1 else 0#1), LV.allX 1, values k⟩⟩

def recovered (rising asynchronous : Fin depth → Bool)
    (values : Fin depth → LV w) : State depth w :=
  fun k => ⟨LV.ofBV (if rising k then 1#1 else 0#1),
    LV.ofBV (if asynchronous k then 1#1 else 0#1), values k⟩

/-- Normalize triggers, assert reset at held clocks, then supply sampling
edges. Separating reset and clock changes also avoids synchronous-control
races in raw replay. Mixed reset kinds erase arbitrary upstream/downstream poison. -/
theorem reset_recovery (rtl : Bool) (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w)
    (values : Fin depth → LV w) (data : LV w) :
    next rtl fs rising asynchronous
      (next rtl fs rising asynchronous
        (next rtl fs rising asynchronous s (resetInput rising values false false data))
        (resetInput rising values true false data))
      (resetInput rising values true true data) = recovered rising asynchronous values := by
  funext k
  cases rtl <;> cases ha : asynchronous k <;> cases hc : rising k <;>
    simp [next, stageNext, resetInput, recovered, ha, hc, Control.sample,
      FourAsync.rtlNext, FourAsync.rohdNext, FourAsync.triggered, FourAsync.triggersKnown,
      FourEvent.rtlNext, FourEvent.rohdNext, LV.edge_known,
      FourRegister.rtlNext, FourRegister.rohdNext, FourRegister.tree, IfTree.rtl,
      IfTree.rohd, LV.isTrue]

theorem recovery_after_prefix (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (a b : State depth w)
    (before suffix : List (Input depth w)) (values : Fin depth → LV w) (data : LV w)
    (hs : ∀ i ∈ suffix, safe i) :
    (before ++ resetInput rising values false false data ::
      resetInput rising values true false data :: resetInput rising values true true data :: suffix).foldl
      (next true fs rising asynchronous) a =
    (before ++ resetInput rising values false false data ::
      resetInput rising values true false data :: resetInput rising values true true data :: suffix).foldl
      (next false fs rising asynchronous) b := by
  simp only [List.foldl_append, List.foldl_cons]
  rw [reset_recovery, reset_recovery]
  apply runs_agree fs rising asynchronous _ suffix _ hs
  intro k
  cases hc : rising k <;> cases ha : asynchronous k <;>
    simp [recovered, hc, ha, LV.known, LV.ofBV]

def capture (rising : Bool) (s : FourAsync.State w) (c : Control w) : Bool :=
  LV.edge rising s.clock c.clock && LV.isTrue c.enable

/-- In a reset-free, valid-trigger episode, each stage either captures its
transformed old predecessor or holds. Payload rails need not be known. -/
theorem capture_or_hold (rtl : Bool) (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w) (i : Input depth w)
    (hh : historiesKnown s) (hs : safe i)
    (hr : ∀ k, (i.controls k).reset = LV.ofBV 0#1) (k : Fin depth) :
    (next rtl fs rising asynchronous s i k).value =
      if capture (rising k) (s k) (i.controls k) then
        fs k (predecessor s i.data k) else (s k).value := by
  have he : LV.edge true (s k).reset (LV.ofBV 0#1) = false := by
    simp [LV.edge, LV.same, LV.isTrue, LV.ofBV, LV.known]
  have hrtl :
      (next true fs rising asynchronous s i k).value =
        if capture (rising k) (s k) (i.controls k) then
          fs k (predecessor s i.data k) else (s k).value := by
    cases ha : asynchronous k <;>
      cases hc : LV.edge (rising k) (s k).clock (i.controls k).clock <;>
      simp [next, stageNext, ha, FourAsync.rtlNext, FourAsync.triggered,
        FourEvent.rtlNext, FourRegister.rtlNext, FourRegister.tree, IfTree.rtl,
        Control.sample, capture, hr k, he, hc, LV.isTrue]
  cases rtl
  · rw [← next_agrees fs rising asynchronous s i hh hs]
    exact hrtl
  · exact hrtl

theorem poison_capture (rtl : Bool) (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool) (s : State depth w) (i : Input depth w)
    (hh : historiesKnown s) (hs : safe i)
    (hr : ∀ k, (i.controls k).reset = LV.ofBV 0#1) (k : Fin depth)
    (he : capture (rising k) (s k) (i.controls k) = true)
    (hp : predecessor s i.data k = LV.allX w) (hf : fs k (LV.allX w) = LV.allX w) :
    (next rtl fs rising asynchronous s i k).value = LV.allX w := by
  rw [capture_or_hold rtl fs rising asynchronous s i hh hs hr k, he]
  simpa only [hp, ite_true] using hf

def signal (s : State depth w) (data : LV w) : Nat → LV w
  | 0 => data
  | k + 1 => if h : k < depth then (s ⟨k, h⟩).value else LV.allX w

theorem signal_predecessor (s : State depth w) (data : LV w) (k : Fin depth) :
    signal s data k.val = predecessor s data k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => simp [signal, predecessor, Nat.lt_of_succ_lt hk]

/-- Reuse the generic deadline theorem, for either four-state interpretation.
Bounds count enabled captures, not merely clock transitions. -/
theorem independent_settles (rtl : Bool) (fs : Fin depth → LV w → LV w)
    (rising asynchronous : Fin depth → Bool)
    (states : Nat → State depth w) (inputs : Nat → Input depth w)
    (bounds : Nat → Nat) (start : Nat) (x : LV w)
    (steps : ∀ t, states (t + 1) = next rtl fs rising asynchronous (states t) (inputs t))
    (hh : ∀ t, historiesKnown (states t)) (hs : ∀ t, safe (inputs t))
    (hr : ∀ t k, ((inputs t).controls k).reset = LV.ofBV 0#1)
    (stable : ∀ t, start ≤ t → (inputs t).data = x)
    (response : ∀ k : Fin depth, ∀ t, start ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + bounds k.val ∧
        capture (rising k) (states u k) ((inputs u).controls k) = true) :
    ∃ t, start ≤ t ∧ t ≤ start + pipelineEventDelay bounds depth ∧
      ∀ u, t ≤ u → signal (states u) (inputs u).data depth =
        pipelineCompose (fun j => if h : j < depth then fs ⟨j, h⟩ else id) depth x := by
  apply pipeline_independent_settles
    (fun j t => signal (states t) (inputs t).data j)
    (fun j t => if h : j < depth then
      capture (rising ⟨j, h⟩) (states t ⟨j, h⟩) ((inputs t).controls ⟨j, h⟩) else false)
    (fun j => if h : j < depth then fs ⟨j, h⟩ else id) bounds depth start x
  · intro j hj t
    have h := capture_or_hold rtl fs rising asynchronous (states t) (inputs t)
      (hh t) (hs t) (hr t) ⟨j, hj⟩
    rw [← signal_predecessor (states t) (inputs t).data ⟨j, hj⟩] at h
    simpa only [signal, dite_eq_left hj, steps t] using h
  · exact stable
  · intro j hj t ht
    simpa only [dite_eq_left hj] using response ⟨j, hj⟩ t ht

end Rohd.Spec.FourPipeline
