-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- CdcMailbox.lean
-- Single-entry toggle ownership with coordinated reset and ideal clock events.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.ReadyValid

namespace Rohd.Spec

structure CDCControl where
  request : Bool
  acknowledge : Bool
  request1 : Bool
  request2 : Bool
  acknowledge1 : Bool
  acknowledge2 : Bool
  deriving DecidableEq

structure CDCState (α : Type) where
  control : CDCControl
  payload : α

structure CDCInput (α : Type) where
  data : α
  valid : Bool
  ready : Bool
  sourceEdge : Bool
  sinkEdge : Bool
  reset : Bool

theorem cdcState_ext (s t : CDCState α)
    (request : s.control.request = t.control.request)
    (acknowledge : s.control.acknowledge = t.control.acknowledge)
    (request1 : s.control.request1 = t.control.request1)
    (request2 : s.control.request2 = t.control.request2)
    (acknowledge1 : s.control.acknowledge1 = t.control.acknowledge1)
    (acknowledge2 : s.control.acknowledge2 = t.control.acknowledge2)
    (payload : s.payload = t.payload) : s = t := by
  cases s with
  | mk sc sp =>
    cases t with
    | mk tc tp =>
      cases sc
      cases tc
      simp_all

def cdcInitial (resetValue : α) : CDCState α :=
  ⟨⟨false, false, false, false, false, false⟩, resetValue⟩

def cdcReady (c : CDCControl) : Bool := c.request == c.acknowledge2
def cdcValid (c : CDCControl) : Bool := c.request2 != c.acknowledge
def cdcOccupied (c : CDCControl) : Bool := c.request != c.acknowledge
def cdcAccept (c : CDCControl) (valid sourceEdge : Bool) : Bool :=
  sourceEdge && valid && cdcReady c
def cdcEmit (c : CDCControl) (ready sinkEdge : Bool) : Bool :=
  sinkEdge && ready && cdcValid c

/-- Each synchronizer samples old state on its own domain's clock. -/
def cdcControlNext (c : CDCControl) (valid ready sourceEdge sinkEdge : Bool) : CDCControl :=
  { request := if cdcAccept c valid sourceEdge then !c.request else c.request
    acknowledge := if cdcEmit c ready sinkEdge then c.request2 else c.acknowledge
    request1 := if sinkEdge then c.request else c.request1
    request2 := if sinkEdge then c.request1 else c.request2
    acknowledge1 := if sourceEdge then c.acknowledge else c.acknowledge1
    acknowledge2 := if sourceEdge then c.acknowledge1 else c.acknowledge2 }

def cdcNext (s : CDCState α) (i : CDCInput α) (resetValue : α) : CDCState α :=
  if i.reset then cdcInitial resetValue else
    ⟨cdcControlNext s.control i.valid i.ready i.sourceEdge i.sinkEdge,
      if cdcAccept s.control i.valid i.sourceEdge then i.data else s.payload⟩

/-- Synchronizer ordering and ownership prevent stale toggle reuse. -/
def CDCControl.Invariant (c : CDCControl) : Prop :=
  (c.request = c.acknowledge → c.request1 = c.request ∧ c.request2 = c.request) ∧
  (c.request ≠ c.acknowledge → c.acknowledge1 = c.acknowledge ∧ c.acknowledge2 = c.acknowledge) ∧
  (c.request2 = c.request → c.request1 = c.request) ∧
  (c.acknowledge2 = c.acknowledge → c.acknowledge1 = c.acknowledge)

/-- Only the finite control is enumerated; payload type and width are arbitrary. -/
theorem cdcControl_laws (c : CDCControl) (valid ready sourceEdge sinkEdge : Bool)
    (h : c.Invariant) :
    (cdcControlNext c valid ready sourceEdge sinkEdge).Invariant ∧
    (cdcAccept c valid sourceEdge = true → cdcOccupied c = false) ∧
    (cdcValid c = true → cdcOccupied c = true) ∧
    ((cdcAccept c valid sourceEdge && cdcEmit c ready sinkEdge) = false) ∧
    cdcOccupied (cdcControlNext c valid ready sourceEdge sinkEdge) =
      (if cdcEmit c ready sinkEdge then false else
        if cdcAccept c valid sourceEdge then true else cdcOccupied c) ∧
    (cdcOccupied c = true → cdcEmit c ready sinkEdge = false →
      (cdcControlNext c valid ready sourceEdge sinkEdge).request = c.request) ∧
    (cdcValid c = true → cdcEmit c ready sinkEdge = false →
      cdcValid (cdcControlNext c valid ready sourceEdge sinkEdge) = true) := by
  cases c with
  | mk request acknowledge request1 request2 acknowledge1 acknowledge2 =>
    revert h request acknowledge request1 request2 acknowledge1 acknowledge2
      valid ready sourceEdge sinkEdge
    unfold CDCControl.Invariant
    decide

theorem cdc_initial_invariant (resetValue : α) : (cdcInitial resetValue).control.Invariant := by
  simp [cdcInitial, CDCControl.Invariant]

theorem cdc_next_invariant (s : CDCState α) (i : CDCInput α) (resetValue : α)
    (h : s.control.Invariant) : (cdcNext s i resetValue).control.Invariant := by
  cases hr : i.reset
  · simpa [cdcNext, hr] using (cdcControl_laws s.control i.valid i.ready i.sourceEdge i.sinkEdge h).1
  · simpa [cdcNext, hr] using cdc_initial_invariant resetValue

def cdcContents (s : CDCState α) : List α :=
  if cdcOccupied s.control then [s.payload] else []

def cdcAccepted (s : CDCState α) (i : CDCInput α) : List α :=
  if !i.reset && cdcAccept s.control i.valid i.sourceEdge then [i.data] else []

def cdcEmitted (s : CDCState α) (i : CDCInput α) : List α :=
  if !i.reset && cdcEmit s.control i.ready i.sinkEdge then [s.payload] else []

/-- A reset-free step neither loses, duplicates, nor reorders transactions. -/
theorem cdc_conservation (s : CDCState α) (i : CDCInput α) (resetValue : α)
    (h : s.control.Invariant) (resetFree : i.reset = false) :
    cdcEmitted s i ++ cdcContents (cdcNext s i resetValue) =
      cdcContents s ++ cdcAccepted s i := by
  obtain ⟨_, idle, pending, exclusive, occupied, _, _⟩ :=
    cdcControl_laws s.control i.valid i.ready i.sourceEdge i.sinkEdge h
  have emittedPending : cdcEmit s.control i.ready i.sinkEdge = true →
      cdcOccupied s.control = true := by
    intro he
    simp only [cdcEmit, Bool.and_eq_true] at he
    exact pending he.2
  simp only [cdcEmitted, cdcAccepted, resetFree, Bool.not_false, Bool.true_and,
    cdcNext, Bool.false_eq_true, ite_false, cdcContents, occupied]
  cases ha : cdcAccept s.control i.valid i.sourceEdge <;>
    cases he : cdcEmit s.control i.ready i.sinkEdge <;>
    simp_all

def cdcRun (s : CDCState α) (inputs : List (CDCInput α)) (resetValue : α) : CDCState α :=
  inputs.foldl (fun s i => cdcNext s i resetValue) s

def cdcAcceptedRun (s : CDCState α) (resetValue : α) : List (CDCInput α) → List α
  | [] => []
  | i :: rest => cdcAccepted s i ++ cdcAcceptedRun (cdcNext s i resetValue) resetValue rest

def cdcEmittedRun (s : CDCState α) (resetValue : α) : List (CDCInput α) → List α
  | [] => []
  | i :: rest => cdcEmitted s i ++ cdcEmittedRun (cdcNext s i resetValue) resetValue rest

theorem cdc_run_conservation (s : CDCState α) (inputs : List (CDCInput α)) (resetValue : α)
    (h : s.control.Invariant) (resetFree : ∀ i ∈ inputs, i.reset = false) :
    cdcEmittedRun s resetValue inputs ++ cdcContents (cdcRun s inputs resetValue) =
      cdcContents s ++ cdcAcceptedRun s resetValue inputs := by
  induction inputs generalizing s with
  | nil => simp [cdcRun, cdcEmittedRun, cdcAcceptedRun]
  | cons i rest ih =>
    have tail := ih (cdcNext s i resetValue) (cdc_next_invariant s i resetValue h)
      (fun j hj => resetFree j (by simp [hj]))
    simp only [cdcRun, List.foldl_cons] at *
    simp only [cdcEmittedRun, cdcAcceptedRun, List.append_assoc]
    rw [tail, ← List.append_assoc, cdc_conservation s i resetValue h (resetFree i (by simp)),
      List.append_assoc]

theorem cdc_reset_cancels (s : CDCState α) (i : CDCInput α) (resetValue : α)
    (reset : i.reset = true) :
    cdcNext s i resetValue = cdcInitial resetValue ∧
      cdcContents (cdcNext s i resetValue) = [] ∧
      cdcAccepted s i = [] ∧ cdcEmitted s i = [] := by
  simp [cdcNext, reset, cdcInitial, cdcContents, cdcOccupied, cdcAccepted, cdcEmitted]

theorem cdc_release_hold (i : CDCInput α) (resetValue : α)
    (reset : i.reset = false) (source : i.sourceEdge = false) (sink : i.sinkEdge = false) :
    cdcNext (cdcInitial resetValue) i resetValue = cdcInitial resetValue := by
  simp [cdcNext, cdcInitial, cdcControlNext, cdcAccept, cdcEmit, reset, source, sink]

theorem cdc_payload_owned (s : CDCState α) (i : CDCInput α) (resetValue : α)
    (h : s.control.Invariant) (reset : i.reset = false) (pending : cdcOccupied s.control = true) :
    (cdcNext s i resetValue).payload = s.payload := by
  have idle := (cdcControl_laws s.control i.valid i.ready i.sourceEdge i.sinkEdge h).2.1
  have blocked : cdcAccept s.control i.valid i.sourceEdge = false := by
    cases ha : cdcAccept s.control i.valid i.sourceEdge
    · rfl
    · have := idle ha; simp_all
  simp [cdcNext, reset, blocked]

theorem cdc_pending_hold (s : CDCState α) (i : CDCInput α) (resetValue : α)
    (h : s.control.Invariant) (reset : i.reset = false) (pending : cdcOccupied s.control = true)
    (blocked : cdcEmit s.control i.ready i.sinkEdge = false) :
    cdcOccupied (cdcNext s i resetValue).control = true ∧
      (cdcNext s i resetValue).control.request = s.control.request ∧
      (cdcNext s i resetValue).payload = s.payload := by
  obtain ⟨_, idle, _, _, occupied, requestHeld, _⟩ :=
    cdcControl_laws s.control i.valid i.ready i.sourceEdge i.sinkEdge h
  have accept : cdcAccept s.control i.valid i.sourceEdge = false := by
    cases ha : cdcAccept s.control i.valid i.sourceEdge
    · rfl
    · have hi := idle ha; rw [pending] at hi; contradiction
  exact ⟨by simpa [cdcNext, reset, blocked, accept, pending] using occupied,
    by simpa [cdcNext, reset] using requestHeld pending blocked,
    cdc_payload_owned s i resetValue h reset pending⟩

theorem cdc_accept_stores (s : CDCState α) (i : CDCInput α) (resetValue : α)
    (h : s.control.Invariant) (reset : i.reset = false)
    (accepted : cdcAccept s.control i.valid i.sourceEdge = true) :
    cdcOccupied (cdcNext s i resetValue).control = true ∧
      (cdcNext s i resetValue).payload = i.data := by
  obtain ⟨_, _, _, exclusive, occupied, _, _⟩ :=
    cdcControl_laws s.control i.valid i.ready i.sourceEdge i.sinkEdge h
  have blocked : cdcEmit s.control i.ready i.sinkEdge = false := by
    simpa [accepted] using exclusive
  exact ⟨by simpa [cdcNext, reset, accepted, blocked] using occupied,
    by simp [cdcNext, reset, accepted]⟩

def cdcTrace (states : Nat → CDCState α) (inputs : Nat → CDCInput α) : RVTrace α :=
  ⟨fun t => cdcValid (states t).control,
    fun t => (inputs t).sinkEdge && (inputs t).ready,
    fun t => (inputs t).reset, fun t => (states t).payload⟩

theorem cdc_holds_output (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant) :
    (cdcTrace states inputs).HoldsOffer := by
  intro t hr hr' hv hn
  have reset : (inputs t).reset = false := hr
  have valid : cdcValid (states t).control = true := hv
  have blocked : cdcEmit (states t).control (inputs t).ready (inputs t).sinkEdge = false := by
    change ((inputs t).sinkEdge && (inputs t).ready) = false at hn
    simp [cdcEmit, hn]
  obtain ⟨_, _, pending, _, _, _, held⟩ :=
    cdcControl_laws (states t).control (inputs t).valid (inputs t).ready
      (inputs t).sourceEdge (inputs t).sinkEdge (invariant t)
  constructor
  · simpa [cdcTrace, steps, cdcNext, reset] using held valid blocked
  · simpa [cdcTrace, steps] using cdc_payload_owned (states t) (inputs t) resetValue
      (invariant t) hr (pending valid)

/-- Crossing and receiver response obligations are scoped to this pending item.
The receiver's ready opportunity must coincide with its own sampling edge. -/
theorem cdc_pending_progress (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : (cdcTrace states inputs).ResetFreeFrom start)
    (pending : cdcOccupied (states start).control = true)
    (crossing : Within start syncBound
      (fun t => (states t).control.request2 = (states start).control.request))
    (receiver : ∀ t, start ≤ t → (cdcTrace states inputs).Pending start t →
      cdcValid (states t).control = true →
      Within t readyBound (fun u => (cdcTrace states inputs).ready u = true)) :
    ∃ t, start ≤ t ∧ t ≤ start + syncBound + readyBound ∧
      (cdcTrace states inputs).Transfer t ∧ (states t).payload = (states start).payload := by
  let tr := cdcTrace states inputs
  let p := fun t => start ≤ t ∧ cdcOccupied (states t).control = true ∧
    (states t).control.request = (states start).control.request ∧
    (states t).payload = (states start).payload ∧ tr.Pending start t
  have hold (t : Nat) (hp : p t)
      (hn : ¬(tr.Transfer t ∨ (states t).control.request2 = (states start).control.request)) :
      p (t + 1) := by
    have reset : (inputs t).reset = false := resetFree t hp.1
    have blocked : cdcEmit (states t).control (inputs t).ready (inputs t).sinkEdge = false := by
      cases he : cdcEmit (states t).control (inputs t).ready (inputs t).sinkEdge
      · rfl
      · exact False.elim (hn (Or.inl (by
          simp only [cdcEmit, Bool.and_eq_true] at he
          exact ⟨reset, he.2, by simpa only [tr, cdcTrace, Bool.and_eq_true] using he.1⟩)))
    obtain ⟨occupied, requestHeld, payloadHeld⟩ :=
      cdc_pending_hold (states t) (inputs t) resetValue (invariant t) reset hp.2.1 blocked
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · simpa [steps] using occupied
    · simpa [steps] using requestHeld.trans hp.2.2.1
    · simpa [steps] using payloadHeld.trans hp.2.2.2.1
    · intro u hu hlt
      by_cases hut : u < t
      · exact hp.2.2.2.2 u hu hut
      · have : u = t := by omega
        subst u
        exact fun he => hn (Or.inl he)
  obtain ⟨r, hr, deadline, arrived⟩ := crossing
  obtain ⟨t, ht, htr, hp, event⟩ := stable_until_event p
    (fun t => tr.Transfer t ∨ (states t).control.request2 = (states start).control.request)
    hold (show p start from ⟨by omega, pending, rfl, rfl, fun _ _ hlt => by omega⟩)
    (show tr.Transfer (start + (r - start)) ∨
      (states (start + (r - start))).control.request2 = (states start).control.request from by
        rw [Nat.add_sub_of_le hr]; exact Or.inr arrived)
  rw [Nat.add_sub_of_le hr] at htr
  rcases event with emitted | arrived
  · exact ⟨t, ht, by omega, emitted, hp.2.2.2.1⟩
  · have valid : cdcValid (states t).control = true := by
      have unequal : (states t).control.request ≠ (states t).control.acknowledge := by
        simpa [cdcOccupied] using hp.2.1
      simp [cdcValid, arrived, ← hp.2.2.1, unequal]
    obtain ⟨u, htu, ubound, ready⟩ := receiver t ht hp.2.2.2.2 valid
    obtain ⟨d, htd, hdu, transfer, payload⟩ := rv_offer_progress tr
      (cdc_holds_output states inputs resetValue steps invariant)
      (fun k hk => resetFree k (by omega)) valid
      (show tr.ready (t + (u - t)) = true from by simpa [Nat.add_sub_of_le htu] using ready)
    rw [Nat.add_sub_of_le htu] at hdu
    exact ⟨d, by omega, by omega, transfer, payload.trans hp.2.2.2.1⟩

theorem cdc_accepted_progress (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : (cdcTrace states inputs).ResetFreeFrom start)
    (accepted : cdcAccept (states start).control (inputs start).valid (inputs start).sourceEdge = true)
    (crossing : Within (start + 1) syncBound
      (fun t => (states t).control.request2 = (states (start + 1)).control.request))
    (receiver : ∀ t, start + 1 ≤ t → (cdcTrace states inputs).Pending (start + 1) t →
      cdcValid (states t).control = true →
      Within t readyBound (fun u => (cdcTrace states inputs).ready u = true)) :
    ∃ t, start < t ∧ t ≤ start + 1 + syncBound + readyBound ∧
      (cdcTrace states inputs).Transfer t ∧ (states t).payload = (inputs start).data := by
  obtain ⟨stored, payload⟩ := cdc_accept_stores (states start) (inputs start) resetValue
    (invariant start) (resetFree start (Nat.le_refl _)) accepted
  rw [← steps] at stored payload
  obtain ⟨t, ht, deadline, transfer, delivered⟩ := cdc_pending_progress states inputs
    resetValue steps invariant (fun t ht => resetFree t (by omega)) stored crossing receiver
  exact ⟨t, by omega, deadline, transfer, delivered.trans payload⟩

/-- Two ideal receiver-domain flops synchronize a held request. The clock
response bound is in event indices, and contains only actual receiver edges. -/
theorem cdc_request_settles (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (resetFree : ∀ t, (inputs t).reset = false)
    (stable : ∀ t, start ≤ t → (states t).control.request = request)
    (clock : ∀ t, start ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + bound ∧ (inputs u).sinkEdge = true) :
    ∃ t, start ≤ t ∧ t ≤ start + 2 * (bound + 1) ∧
      ∀ u, t ≤ u → (states u).control.request2 = request := by
  let signals := fun stage time =>
    if stage = 0 then (states time).control.request
    else if stage = 1 then (states time).control.request1 else (states time).control.request2
  have evolution (stage : Nat) (hs : stage < 2) (time : Nat) :
      signals (stage + 1) (time + 1) =
        if (inputs time).sinkEdge then signals stage time else signals (stage + 1) time := by
    rcases (show stage = 0 ∨ stage = 1 by omega) with rfl | rfl
    all_goals simp [signals, steps, cdcNext, cdcControlNext, resetFree]
  simpa [signals, pipelineEventDelay_uniform, pipelineCompose] using
    pipeline_independent_settles signals (fun _ t => (inputs t).sinkEdge)
      (fun _ x => x) (fun _ => bound) 2 start request evolution stable
      (fun _ _ t ht => clock t ht)

/-- Actual receiver clock recurrence suffices for eventual delivery. Ready is
required only during the pending episode, at receiver sampling edges. -/
theorem cdc_fair_pending_progress (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = false)
    (pending : cdcOccupied (states start).control = true)
    (clock : ∀ t, start ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + clockBound ∧ (inputs u).sinkEdge = true)
    (receiver : ∀ t, start ≤ t → (cdcTrace states inputs).Pending start t →
      cdcValid (states t).control = true →
      Within t readyBound (fun u => (cdcTrace states inputs).ready u = true)) :
    ∃ t, start ≤ t ∧ (cdcTrace states inputs).Transfer t ∧
      (states t).payload = (states start).payload := by
  by_cases eventual : ∃ t, start ≤ t ∧ (cdcTrace states inputs).Transfer t
  · obtain ⟨t, ht, he⟩ := eventual
    have p := stable_until_event
      (fun u => start ≤ u ∧ cdcOccupied (states u).control = true ∧
        (states u).payload = (states start).payload)
      (fun u => (cdcTrace states inputs).Transfer u)
      (fun u hp hn => by
        have blocked : cdcEmit (states u).control (inputs u).ready (inputs u).sinkEdge = false := by
          by_cases h : cdcEmit (states u).control (inputs u).ready (inputs u).sinkEdge = true
          · have fire : (cdcTrace states inputs).Transfer u := by
              simpa [cdcTrace, RVTrace.Transfer, cdcEmit, resetFree, Bool.and_eq_true,
                and_assoc, and_comm, and_left_comm] using h
            exact False.elim (hn fire)
          · exact Bool.eq_false_iff.mpr h
        obtain ⟨occupied, _, payload⟩ := cdc_pending_hold _ _ resetValue (invariant u)
          (resetFree u) hp.2.1 blocked
        exact ⟨by omega, by simpa [steps] using occupied, by simpa [steps] using payload.trans hp.2.2⟩)
      (show start ≤ start ∧ cdcOccupied (states start).control = true ∧
        (states start).payload = (states start).payload from ⟨by omega, pending, rfl⟩)
      (show (cdcTrace states inputs).Transfer (start + (t - start)) from by
        simpa [Nat.add_sub_of_le ht] using he)
    obtain ⟨u, hu, _, hp, he⟩ := p
    exact ⟨u, hu, he, hp.2.2⟩
  · have stable (t : Nat) (ht : start ≤ t) :
        cdcOccupied (states t).control = true ∧
          (states t).control.request = (states start).control.request := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction n with
      | zero => exact ⟨pending, rfl⟩
      | succ n ih =>
        have blocked : cdcEmit (states (start + n)).control
            (inputs (start + n)).ready (inputs (start + n)).sinkEdge = false := by
          by_cases h : cdcEmit (states (start + n)).control
              (inputs (start + n)).ready (inputs (start + n)).sinkEdge = true
          · have fire : (cdcTrace states inputs).Transfer (start + n) := by
              simpa [cdcTrace, RVTrace.Transfer, cdcEmit, resetFree, Bool.and_eq_true,
                and_assoc, and_comm, and_left_comm] using h
            exact False.elim (eventual ⟨_, by omega, fire⟩)
          · exact Bool.eq_false_iff.mpr h
        obtain ⟨occupied, request, _⟩ := cdc_pending_hold _ _ resetValue
          (invariant (start + n)) (resetFree _) (ih (by omega)).1 blocked
        have hs :
            cdcOccupied (cdcNext (states (start + n)) (inputs (start + n)) resetValue).control = true ∧
            (cdcNext (states (start + n)) (inputs (start + n)) resetValue).control.request =
              (states start).control.request := ⟨occupied, request.trans (ih (by omega)).2⟩
        rw [show start + (n + 1) = (start + n) + 1 by omega, steps]
        exact hs
    obtain ⟨r, hr, deadline, arrived⟩ := cdc_request_settles states inputs resetValue steps
      resetFree (fun t ht => (stable t ht).2) clock
    obtain ⟨t, ht, _, fire, _⟩ := cdc_pending_progress states inputs resetValue steps invariant
      (fun t _ => resetFree t) pending ⟨r, hr, deadline, arrived r (Nat.le_refl _)⟩ receiver
    exact False.elim (eventual ⟨t, ht, fire⟩)

/-- A held acknowledgment propagates through the two source-domain flops. -/
theorem cdc_acknowledge_settles (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (resetFree : ∀ t, (inputs t).reset = false)
    (stable : ∀ t, start ≤ t → (states t).control.acknowledge = acknowledge)
    (clock : ∀ t, start ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + bound ∧ (inputs u).sourceEdge = true) :
    ∃ t, start ≤ t ∧ t ≤ start + 2 * (bound + 1) ∧
      ∀ u, t ≤ u → (states u).control.acknowledge2 = acknowledge := by
  let signals := fun stage time =>
    if stage = 0 then (states time).control.acknowledge
    else if stage = 1 then (states time).control.acknowledge1 else (states time).control.acknowledge2
  have evolution (stage : Nat) (hs : stage < 2) (time : Nat) :
      signals (stage + 1) (time + 1) =
        if (inputs time).sourceEdge then signals stage time else signals (stage + 1) time := by
    rcases (show stage = 0 ∨ stage = 1 by omega) with rfl | rfl
    all_goals simp [signals, steps, cdcNext, cdcControlNext, resetFree]
  simpa [signals, pipelineEventDelay_uniform, pipelineCompose] using
    pipeline_independent_settles signals (fun _ t => (inputs t).sourceEdge)
      (fun _ x => x) (fun _ => bound) 2 start acknowledge evolution stable
      (fun _ _ t ht => clock t ht)

/-- An acknowledged mailbox eventually returns source capacity. A new source
transaction cannot invalidate this witness: accepting it already requires ready. -/
theorem cdc_capacity_returns (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = false)
    (idle : cdcOccupied (states start).control = false)
    (clock : ∀ t, start ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + bound ∧ (inputs u).sourceEdge = true) :
    ∃ t, start ≤ t ∧ cdcReady (states t).control = true := by
  by_cases ready : ∃ t, start ≤ t ∧ cdcReady (states t).control = true
  · exact ready
  · have same : (states start).control.request = (states start).control.acknowledge := by
      simpa [cdcOccupied] using idle
    have stable (t : Nat) (ht : start ≤ t) :
        (states t).control.request = (states start).control.request ∧
        (states t).control.acknowledge = (states start).control.acknowledge ∧
        cdcOccupied (states t).control = false := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
      induction n with
      | zero => exact ⟨rfl, rfl, idle⟩
      | succ n ih =>
        have old := ih (by omega)
        have hr : cdcReady (states (start + n)).control = false := by
          exact Bool.eq_false_iff.mpr (fun h => ready ⟨_, by omega, h⟩)
        have hv : cdcValid (states (start + n)).control = false := by
          have pending := (cdcControl_laws (states (start + n)).control
            (inputs (start + n)).valid (inputs (start + n)).ready
            (inputs (start + n)).sourceEdge (inputs (start + n)).sinkEdge
            (invariant (start + n))).2.2.1
          exact Bool.eq_false_iff.mpr (fun h => by
            have hp := pending h; rw [old.2.2] at hp; contradiction)
        rw [show start + (n + 1) = (start + n) + 1 by omega, steps]
        simp [cdcNext, cdcControlNext, cdcAccept, cdcEmit, cdcOccupied,
          resetFree, hr, hv, old.1, old.2.1, same]
    obtain ⟨t, ht, _, propagated⟩ := cdc_acknowledge_settles states inputs resetValue steps
      resetFree (fun u hu => (stable u hu).2.1) clock
    have returned : cdcReady (states t).control = true := by
      simp [cdcReady, (stable t ht).1, propagated t (Nat.le_refl _), same]
    exact False.elim (ready ⟨t, ht, returned⟩)

theorem cdc_transfer_iff (states : Nat → CDCState α) (inputs : Nat → CDCInput α) (t : Nat)
    (reset : (inputs t).reset = false) :
    (cdcTrace states inputs).Transfer t ↔
      cdcEmit (states t).control (inputs t).ready (inputs t).sinkEdge = true := by
  simp [cdcTrace, RVTrace.Transfer, cdcEmit, reset, Bool.and_eq_true,
    and_assoc, and_comm]

/-- Finite absence of a transfer preserves ownership only through that window. -/
theorem cdc_pending_interval (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : (cdcTrace states inputs).ResetFreeFrom start)
    (pending : cdcOccupied (states start).control = true)
    (absent : ∀ t, start ≤ t → t < finish → ¬(cdcTrace states inputs).Transfer t) :
    ∀ t, start ≤ t → t ≤ finish →
      cdcOccupied (states t).control = true ∧
      (states t).control.request = (states start).control.request ∧
      (states t).payload = (states start).payload := by
  have forward (n : Nat) (hn : start + n ≤ finish) :
      cdcOccupied (states (start + n)).control = true ∧
      (states (start + n)).control.request = (states start).control.request ∧
      (states (start + n)).payload = (states start).payload := by
    induction n with
    | zero => exact ⟨pending, rfl, rfl⟩
    | succ n ih =>
      have old := ih (by omega)
      have reset : (inputs (start + n)).reset = false := resetFree _ (by omega)
      have blocked : cdcEmit (states (start + n)).control
          (inputs (start + n)).ready (inputs (start + n)).sinkEdge = false :=
        Bool.eq_false_iff.mpr (fun h => absent _ (by omega) (by omega)
          ((cdc_transfer_iff states inputs _ reset).mpr h))
      have next := cdc_pending_hold _ _ resetValue (invariant _) reset old.1 blocked
      rw [show start + (n + 1) = (start + n) + 1 by omega, steps]
      exact ⟨next.1, next.2.1.trans old.2.1, next.2.2.trans old.2.2⟩
  intro t ht finishBound
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact forward n finishBound

/-- Any transfer witness yields a first transfer carrying the original item. -/
theorem cdc_first_transfer (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : (cdcTrace states inputs).ResetFreeFrom start)
    (pending : cdcOccupied (states start).control = true)
    (event : Within start bound (fun t => (cdcTrace states inputs).Transfer t)) :
    ∃ t, start ≤ t ∧ t ≤ start + bound ∧ (cdcTrace states inputs).Transfer t ∧
      (states t).payload = (states start).payload := by
  obtain ⟨t, ht, deadline, fire⟩ := event
  obtain ⟨u, hu, ub, hp, transfer⟩ := stable_until_event
    (fun u => start ≤ u ∧ cdcOccupied (states u).control = true ∧
      (states u).payload = (states start).payload)
    (fun u => (cdcTrace states inputs).Transfer u)
    (fun u hp hn => by
      have reset : (inputs u).reset = false := resetFree u hp.1
      have blocked : cdcEmit (states u).control (inputs u).ready (inputs u).sinkEdge = false :=
        Bool.eq_false_iff.mpr (fun h => hn ((cdc_transfer_iff states inputs u reset).mpr h))
      have next := cdc_pending_hold _ _ resetValue (invariant u) reset hp.2.1 blocked
      exact ⟨by omega, by simpa [steps] using next.1, by simpa [steps] using next.2.2.trans hp.2.2⟩)
    (show start ≤ start ∧ cdcOccupied (states start).control = true ∧
      (states start).payload = (states start).payload from ⟨by omega, pending, rfl⟩)
    (show (cdcTrace states inputs).Transfer (start + (t - start)) from by
      simpa [Nat.add_sub_of_le ht] using fire)
  rw [Nat.add_sub_of_le ht] at ub
  exact ⟨u, hu, by omega, transfer, hp.2.2⟩

/-- A delivery bound derived from actual receiver-clock response, without a
separate synchronization-arrival assumption or infinite request stability. -/
theorem cdc_clock_pending_deadline (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = false)
    (pending : cdcOccupied (states start).control = true)
    (clock : ∀ t, start ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + clockBound ∧ (inputs u).sinkEdge = true)
    (receiver : ∀ t, start ≤ t → (cdcTrace states inputs).Pending start t →
      cdcValid (states t).control = true →
      Within t readyBound (fun u => (cdcTrace states inputs).ready u = true)) :
    ∃ t, start ≤ t ∧ t ≤ start + 2 * (clockBound + 1) + readyBound ∧
      (cdcTrace states inputs).Transfer t ∧ (states t).payload = (states start).payload := by
  by_cases done : Within start (2 * (clockBound + 1) + readyBound)
      (fun t => (cdcTrace states inputs).Transfer t)
  · simpa [Nat.add_assoc] using cdc_first_transfer states inputs resetValue steps invariant
      (fun t _ => resetFree t) pending done
  · have held := cdc_pending_interval states inputs resetValue steps invariant
      (fun t _ => resetFree t) pending
      (finish := start + 2 * (clockBound + 1) + readyBound)
      (fun t ht hlt hfire => done ⟨t, ht, by omega, hfire⟩)
    obtain ⟨r, hr, deadline, arrived⟩ := two_stage_clock_within
      (fun t => (states t).control.request1) (fun t => (states t).control.request2)
      (fun t => (states t).control.request) (fun t => (inputs t).sinkEdge)
      start clockBound (states start).control.request
      (fun t => by simp [steps, cdcNext, cdcControlNext, resetFree])
      (fun t => by simp [steps, cdcNext, cdcControlNext, resetFree])
      (fun t ht hlt => (held t ht (by omega)).2.1) clock
    have owned := held r (by omega) (by omega)
    have valid : cdcValid (states r).control = true := by
      have unequal : (states r).control.request ≠ (states r).control.acknowledge := by
        simpa [cdcOccupied] using owned.1
      simp [cdcValid, arrived, ← owned.2.1, unequal]
    have episode : (cdcTrace states inputs).Pending start r :=
      fun t ht hlt hfire => done ⟨t, ht, by omega, hfire⟩
    obtain ⟨u, hru, ub, ready⟩ := receiver r (by omega) episode valid
    obtain ⟨t, hrt, htu, fire, payload⟩ := rv_offer_progress (cdcTrace states inputs)
      (cdc_holds_output states inputs resetValue steps invariant) (fun t _ => resetFree t) valid
      (show (cdcTrace states inputs).ready (r + (u - r)) = true from by
        simpa [Nat.add_sub_of_le hru] using ready)
    rw [Nat.add_sub_of_le hru] at htu
    exact ⟨t, by omega, by omega, fire, payload.trans owned.2.2⟩

theorem cdc_clock_accepted_deadline (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = false)
    (accepted : cdcAccept (states start).control (inputs start).valid (inputs start).sourceEdge = true)
    (clock : ∀ t, start + 1 ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + clockBound ∧ (inputs u).sinkEdge = true)
    (receiver : ∀ t, start + 1 ≤ t → (cdcTrace states inputs).Pending (start + 1) t →
      cdcValid (states t).control = true →
      Within t readyBound (fun u => (cdcTrace states inputs).ready u = true)) :
    ∃ t, start < t ∧ t ≤ start + 1 + 2 * (clockBound + 1) + readyBound ∧
      (cdcTrace states inputs).Transfer t ∧ (states t).payload = (inputs start).data := by
  obtain ⟨stored, payload⟩ := cdc_accept_stores (states start) (inputs start) resetValue
    (invariant start) (resetFree start) accepted
  rw [← steps] at stored payload
  obtain ⟨t, ht, deadline, transfer, delivered⟩ := cdc_clock_pending_deadline states inputs
    resetValue steps invariant resetFree stored clock receiver
  exact ⟨t, by omega, deadline, transfer, delivered.trans payload⟩

/-- Before capacity returns, an idle mailbox cannot start another request or
acknowledge another item. Stability is needed only up to the finite deadline. -/
theorem cdc_idle_interval (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = false)
    (idle : cdcOccupied (states start).control = false)
    (absent : ∀ t, start ≤ t → t < finish → cdcReady (states t).control = false) :
    ∀ t, start ≤ t → t ≤ finish →
      (states t).control.request = (states start).control.request ∧
      (states t).control.acknowledge = (states start).control.acknowledge ∧
      cdcOccupied (states t).control = false := by
  have same : (states start).control.request = (states start).control.acknowledge := by
    simpa [cdcOccupied] using idle
  have forward (n : Nat) (hn : start + n ≤ finish) :
      (states (start + n)).control.request = (states start).control.request ∧
      (states (start + n)).control.acknowledge = (states start).control.acknowledge ∧
      cdcOccupied (states (start + n)).control = false := by
    induction n with
    | zero => exact ⟨rfl, rfl, idle⟩
    | succ n ih =>
      have old := ih (by omega)
      have hr := absent (start + n) (by omega) (by omega)
      have hv : cdcValid (states (start + n)).control = false := by
        have pending := (cdcControl_laws (states (start + n)).control
          (inputs (start + n)).valid (inputs (start + n)).ready
          (inputs (start + n)).sourceEdge (inputs (start + n)).sinkEdge
          (invariant (start + n))).2.2.1
        exact Bool.eq_false_iff.mpr (fun h => by
          have hp := pending h; rw [old.2.2] at hp; contradiction)
      rw [show start + (n + 1) = (start + n) + 1 by omega, steps]
      simp [cdcNext, cdcControlNext, cdcAccept, cdcEmit, cdcOccupied,
        resetFree, hr, hv, old.1, old.2.1, same]
  intro t ht deadline
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact forward n deadline

theorem cdc_clock_capacity_deadline (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = false)
    (idle : cdcOccupied (states start).control = false)
    (clock : ∀ t, start ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + bound ∧ (inputs u).sourceEdge = true) :
    Within start (2 * (bound + 1)) (fun t => cdcReady (states t).control = true) := by
  by_cases ready : Within start (2 * (bound + 1)) (fun t => cdcReady (states t).control = true)
  · exact ready
  · have held := cdc_idle_interval states inputs resetValue steps invariant resetFree idle
      (finish := start + 2 * (bound + 1))
      (fun t ht hlt => Bool.eq_false_iff.mpr (fun h => ready ⟨t, ht, by omega, h⟩))
    obtain ⟨r, hr, deadline, arrived⟩ := two_stage_clock_within
      (fun t => (states t).control.acknowledge1) (fun t => (states t).control.acknowledge2)
      (fun t => (states t).control.acknowledge) (fun t => (inputs t).sourceEdge)
      start bound (states start).control.acknowledge
      (fun t => by simp [steps, cdcNext, cdcControlNext, resetFree])
      (fun t => by simp [steps, cdcNext, cdcControlNext, resetFree])
      (fun t ht hlt => (held t ht (by omega)).2.1) clock
    have same : (states start).control.request = (states start).control.acknowledge := by
      simpa [cdcOccupied] using idle
    exact ⟨r, by omega, deadline, by simp [cdcReady, (held r (by omega) deadline).1, arrived, same]⟩

theorem cdc_emit_acknowledges (s : CDCState α) (i : CDCInput α) (resetValue : α)
    (invariant : s.control.Invariant) (resetFree : i.reset = false)
    (emitted : cdcEmit s.control i.ready i.sinkEdge = true) :
    cdcOccupied (cdcNext s i resetValue).control = false := by
  obtain ⟨_, _, _, _, occupied, _, _⟩ :=
    cdcControl_laws s.control i.valid i.ready i.sourceEdge i.sinkEdge invariant
  simpa [cdcNext, resetFree, emitted] using occupied

/-- Forward delivery and acknowledgment return compose without restricting
later source traffic. The readiness witness precedes any new acceptance. -/
theorem cdc_clock_roundtrip_deadline (states : Nat → CDCState α) (inputs : Nat → CDCInput α)
    (resetValue : α) (steps : ∀ t, states (t + 1) = cdcNext (states t) (inputs t) resetValue)
    (invariant : ∀ t, (states t).control.Invariant)
    (resetFree : ∀ t, (inputs t).reset = false)
    (accepted : cdcAccept (states start).control (inputs start).valid (inputs start).sourceEdge = true)
    (sinkClock : ∀ t, start + 1 ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + sinkBound ∧ (inputs u).sinkEdge = true)
    (sourceClock : ∀ t, start + 1 ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + sourceBound ∧ (inputs u).sourceEdge = true)
    (receiver : ∀ t, start + 1 ≤ t → (cdcTrace states inputs).Pending (start + 1) t →
      cdcValid (states t).control = true →
      Within t readyBound (fun u => (cdcTrace states inputs).ready u = true)) :
    ∃ delivered returned, start < delivered ∧
      delivered ≤ start + 1 + 2 * (sinkBound + 1) + readyBound ∧
      (cdcTrace states inputs).Transfer delivered ∧
      (states delivered).payload = (inputs start).data ∧
      delivered + 1 ≤ returned ∧ returned ≤ delivered + 1 + 2 * (sourceBound + 1) ∧
      returned ≤ start + 2 + 2 * (sinkBound + 1) + readyBound + 2 * (sourceBound + 1) ∧
      cdcReady (states returned).control = true := by
  obtain ⟨d, hd, deadline, transfer, payload⟩ := cdc_clock_accepted_deadline states inputs
    resetValue steps invariant resetFree accepted sinkClock receiver
  have emitted := (cdc_transfer_iff states inputs d (resetFree d)).mp transfer
  have idle := cdc_emit_acknowledges (states d) (inputs d) resetValue (invariant d) (resetFree d) emitted
  rw [← steps] at idle
  obtain ⟨r, hr, returnedBound, ready⟩ := cdc_clock_capacity_deadline states inputs resetValue
    steps invariant resetFree idle (fun t ht => sourceClock t (by omega))
  exact ⟨d, r, hd, deadline, transfer, payload, hr, returnedBound, by omega, ready⟩

end Rohd.Spec
