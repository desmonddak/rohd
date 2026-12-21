-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ReadyValid.lean
-- Ready/valid endpoint contracts, elastic buffering, safety and progress.
--
-- 2026 December 1
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.Sequential

namespace Rohd.Spec

universe u

/-- A sampled synchronous interface. Reset cancels transfers and pending offers. -/
structure RVTrace (α : Type) where
  valid : Nat → Bool
  ready : Nat → Bool
  reset : Nat → Bool
  data : Nat → α

def RVTrace.Transfer (tr : RVTrace α) (t : Nat) : Prop :=
  tr.reset t = false ∧ tr.valid t = true ∧ tr.ready t = true

/-- Ready may be withdrawn; an unaccepted valid offer and its payload may not. -/
def RVTrace.HoldsOffer (tr : RVTrace α) : Prop :=
  ∀ t, tr.reset t = false → tr.reset (t + 1) = false →
    tr.valid t = true → tr.ready t = false →
      tr.valid (t + 1) = true ∧ tr.data (t + 1) = tr.data t

def RVTrace.ResetFreeFrom (tr : RVTrace α) (start : Nat) : Prop :=
  ∀ t, start ≤ t → tr.reset t = false

/-- Response obligations stop once this transaction episode has transferred. -/
def RVTrace.Pending (tr : RVTrace α) (start t : Nat) : Prop :=
  ∀ u, start ≤ u → u < t → ¬tr.Transfer u

def EventuallyFrom (start : Nat) (p : Nat → Prop) : Prop :=
  ∃ t, start ≤ t ∧ p t

/-- Recurring opportunities: a response exists after every finite time. -/
def RecursFrom (start : Nat) (p : Nat → Prop) : Prop :=
  ∀ t, start ≤ t → EventuallyFrom t p

/-- Persistence converts a future opportunity into a bounded joint event. -/
theorem stable_until_event (p event : Nat → Prop)
    (hold : ∀ t, p t → ¬event t → p (t + 1))
    (hp : p start) (he : event (start + delay)) :
    ∃ t, start ≤ t ∧ t ≤ start + delay ∧ p t ∧ event t := by
  induction delay generalizing start with
  | zero => exact ⟨start, by omega, by omega, hp, he⟩
  | succ delay ih =>
    by_cases h : event start
    · exact ⟨start, by omega, by omega, hp, h⟩
    · have hp' := hold start hp h
      obtain ⟨t, hlo, hhi, hp, he⟩ :=
        ih hp' (show event ((start + 1) + delay) from by
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he)
      exact ⟨t, by omega, by omega, hp, he⟩

/-- A ready response by a deadline accepts the original payload by that deadline. -/
theorem rv_offer_progress (tr : RVTrace α) (holds : tr.HoldsOffer)
    (resetFree : tr.ResetFreeFrom start) (hv : tr.valid start = true)
    (hr : tr.ready (start + delay) = true) :
    ∃ t, start ≤ t ∧ t ≤ start + delay ∧ tr.Transfer t ∧
      tr.data t = tr.data start := by
  have h := stable_until_event
    (fun t => start ≤ t ∧ tr.valid t = true ∧ tr.data t = tr.data start)
    (fun t => tr.ready t = true)
    (fun t hp hn => by
      have hr : tr.ready t = false := Bool.eq_false_iff.mpr hn
      obtain ⟨hv, hd⟩ := holds t (resetFree t hp.1)
        (resetFree (t + 1) (by omega)) hp.2.1 hr
      exact ⟨by omega, hv, hd.trans hp.2.2⟩)
    (show start ≤ start ∧ tr.valid start = true ∧ tr.data start = tr.data start
      from ⟨Nat.le_refl _, hv, rfl⟩) hr
  obtain ⟨t, hlo, hhi, hp, hr⟩ := h
  exact ⟨t, hlo, hhi, ⟨resetFree t hlo, hp.2.1, hr⟩, hp.2.2⟩

inductive RVSourcePolicy where
  | independent
  | waitForReady
  deriving DecidableEq

inductive RVSinkPolicy where
  | independent
  | waitForValid
  deriving DecidableEq

/-- Response guarantees for one pending, reset-free transaction episode.
Waiting is permitted, not required; these do not prescribe assertion order. -/
def RVTrace.SourceResponds (tr : RVTrace α) (policy : RVSourcePolicy)
    (start : Nat) : Prop :=
  match policy with
  | .independent => EventuallyFrom start (fun t => tr.valid t = true)
  | .waitForReady => ∀ t, start ≤ t → tr.Pending start t → tr.ready t = true →
      EventuallyFrom t (fun u => tr.valid u = true)

def RVTrace.SinkResponds (tr : RVTrace α) (policy : RVSinkPolicy)
    (start : Nat) : Prop :=
  match policy with
  | .independent => ∀ t, start ≤ t → tr.Pending start t →
      EventuallyFrom t (fun u => tr.ready u = true)
  | .waitForValid => ∀ t, start ≤ t → tr.Pending start t → tr.valid t = true →
      EventuallyFrom t (fun u => tr.ready u = true)

def RVCompatible (source : RVSourcePolicy) (sink : RVSinkPolicy) : Prop :=
  source = .independent ∨ sink = .independent

/-- Either endpoint must break circular waiting. Fairness is an explicit premise. -/
theorem rv_compatible_progress (tr : RVTrace α) (holds : tr.HoldsOffer)
    (resetFree : tr.ResetFreeFrom start)
    (compatible : RVCompatible source sink)
    (hs : tr.SourceResponds source start) (hr : tr.SinkResponds sink start) :
    EventuallyFrom start tr.Transfer := by
  by_cases done : EventuallyFrom start tr.Transfer
  · exact done
  have pending (t : Nat) : tr.Pending start t :=
    fun u hu _ hfire => done ⟨u, hu, hfire⟩
  have offered (t : Nat) (ht : start ≤ t) (hv : tr.valid t = true)
      (hready : EventuallyFrom t (fun u => tr.ready u = true)) :
      EventuallyFrom start tr.Transfer := by
    obtain ⟨u, htu, hu⟩ := hready
    obtain ⟨v, htv, _, hfire, _⟩ := rv_offer_progress tr holds
      (fun k hk => resetFree k (by omega)) hv
      (show tr.ready (t + (u - t)) = true from by simpa [Nat.add_sub_of_le htu] using hu)
    exact ⟨v, by omega, hfire⟩
  cases source with
  | independent =>
    obtain ⟨t, ht, hv⟩ := hs
    cases sink with
    | independent => exact offered t ht hv (hr t ht (pending t))
    | waitForValid => exact offered t ht hv (hr t ht (pending t) hv)
  | waitForReady =>
    have hind : sink = .independent := by
      rcases compatible with h | h
      · contradiction
      · exact h
    subst sink
    obtain ⟨r, hrstart, hready⟩ := hr start (Nat.le_refl _) (pending start)
    obtain ⟨t, hrt, hv⟩ := hs r hrstart (pending r) hready
    exact offered t (by omega) hv (hr t (by omega) (pending t))

/-- A completely quiescent trace satisfies both waiting response contracts. -/
theorem rv_circular_wait_deadlock :
    let tr : RVTrace Unit := ⟨fun _ => false, fun _ => false,
      fun _ => false, fun _ => ()⟩
    tr.SourceResponds .waitForReady 0 ∧ tr.SinkResponds .waitForValid 0 ∧
      tr.HoldsOffer ∧ tr.ResetFreeFrom 0 ∧ ¬EventuallyFrom 0 tr.Transfer := by
  simp [RVTrace.SourceResponds, RVTrace.SinkResponds, RVTrace.HoldsOffer,
    RVTrace.ResetFreeFrom, RVTrace.Pending, EventuallyFrom, RVTrace.Transfer]

theorem rv_compatibility_exact (source : RVSourcePolicy) (sink : RVSinkPolicy) :
    RVCompatible source sink ↔
      ∀ tr : RVTrace Unit, tr.HoldsOffer → tr.ResetFreeFrom 0 →
        tr.SourceResponds source 0 → tr.SinkResponds sink 0 →
          EventuallyFrom 0 tr.Transfer := by
  constructor
  · intro compatible tr hold resetFree hs hr
    exact rv_compatible_progress tr hold resetFree compatible hs hr
  · intro progress
    cases source <;> cases sink
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · obtain ⟨hs, hr, hold, resetFree, deadlocked⟩ := rv_circular_wait_deadlock
      exact False.elim (deadlocked (progress _ hold resetFree hs hr))

/-- Slots run from upstream to downstream; empty slots accept without waiting. -/
def rvReady {α : Type u} : List (Option α) → Bool → Bool
  | [], ready => ready
  | q :: rest, ready => q.isNone || rvReady rest ready

/-- All stages read old state. Empty slots are bubbles, not stored transactions. -/
def rvStep {α : Type u} : List (Option α) → Option α → Bool → List (Option α)
  | [], _, _ => []
  | q :: rest, input, ready =>
    (if rvReady (q :: rest) ready then input else q) :: rvStep rest q ready

/-- Naively giving synchronous elastic slots independent sampling events. -/
def rvClockedStep {α : Type u} : List (Option α) → Option α → Bool →
    (Nat → Bool) → List (Option α)
  | [], _, _, _ => []
  | q :: rest, input, ready, clocks =>
    (if clocks 0 && rvReady (q :: rest) ready then input else q) ::
      rvClockedStep rest q ready (fun i => clocks (i + 1))

theorem rvClockedStep_lockstep (qs : List (Option α)) (input : Option α) (ready : Bool) :
    rvClockedStep qs input ready (fun _ => true) = rvStep qs input ready := by
  induction qs generalizing input with
  | nil => rfl
  | cons q rest ih => simp [rvClockedStep, rvStep, ih]

/-- Upstream can clear an item without downstream ever sampling it. -/
theorem rvClockedStep_loses (x : α) :
    rvClockedStep [some x, none] none false (fun i => i == 0) = [none, none] := by
  simp [rvClockedStep, rvReady]

/-- Downstream can capture an item without upstream relinquishing it. -/
theorem rvClockedStep_duplicates (x : α) :
    rvClockedStep [some x, none] none false (fun i => i == 1) = [some x, some x] := by
  simp [rvClockedStep, rvReady]

def rvNext (qs : List (Option α)) (input : Option α) (ready reset : Bool) :=
  if reset then qs.map (fun _ => none) else rvStep qs input ready

def rvOutput {α : Type u} : List (Option α) → Option α → Option α
  | [], input => input
  | q :: rest, _ => rvOutput rest q

/-- Output order, excluding invalid payload bits. -/
def rvContents {α : Type u} : List (Option α) → List α
  | [] => []
  | q :: rest => rvContents rest ++ q.toList

theorem rvReady_downstream (qs : List (Option α)) : rvReady qs true = true := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simp [rvReady, ih]

theorem rvStep_length (qs : List (Option α)) (input : Option α) (ready : Bool) :
    (rvStep qs input ready).length = qs.length := by
  induction qs generalizing input with
  | nil => rfl
  | cons q rest ih => simp only [rvStep, List.length_cons, ih]

theorem rvStep_tail (qs : List (Option α)) (input : Option α) (ready : Bool) :
    (rvStep qs input ready).tail = rvStep qs.tail (qs.headD none) ready := by
  cases qs <;> rfl

/-- Conservation and FIFO order in one step, including simultaneous push/pop.
The empty topology is a combinational pass-through. -/
theorem rvStep_conservation (qs : List (Option α)) (input : Option α) (ready : Bool) :
    (if ready then (rvOutput qs input).toList else []) ++
        rvContents (rvStep qs input ready) =
      rvContents qs ++ (if rvReady qs ready then input.toList else []) := by
  induction qs generalizing input with
  | nil => cases ready <;> simp [rvStep, rvReady, rvContents, rvOutput]
  | cons q rest ih =>
    have h := congrArg
      (fun xs => xs ++ (if rvReady (q :: rest) ready then input else q).toList) (ih q)
    cases q <;> cases hr : rvReady rest ready <;>
      simpa [rvStep, rvReady, rvContents, rvOutput, hr, List.append_assoc] using h

@[simp] private def transferTrace (step : S → I → S) (beats : S → I → List α)
    (s : S) : List I → List α
  | [] => []
  | i :: rest => beats s i ++ transferTrace step beats (step s i) rest

private theorem transferTrace_conservation
    {step : S → I → S} {accepted emitted : S → I → List α} {contents : S → List α}
    (edge : ∀ s i, emitted s i ++ contents (step s i) = contents s ++ accepted s i)
    (s : S) (inputs : List I) :
    transferTrace step emitted s inputs ++ contents (inputs.foldl step s) =
      contents s ++ transferTrace step accepted s inputs := by
  induction inputs generalizing s with
  | nil => simp
  | cons i rest ih =>
    simp only [transferTrace, List.foldl_cons, List.append_assoc, ih]
    rw [← List.append_assoc, edge, List.append_assoc]

def rvAccepted {α : Type u} (qs : List (Option α)) (inputs : List (Option α × Bool)) :
    List α :=
  transferTrace (fun s i => rvStep s i.1 i.2)
    (fun s i => if rvReady s i.2 then i.1.toList else []) qs inputs

def rvEmitted {α : Type u} (qs : List (Option α)) (inputs : List (Option α × Bool)) :
    List α :=
  transferTrace (fun s i => rvStep s i.1 i.2)
    (fun s i => if i.2 then (rvOutput s i.1).toList else []) qs inputs

/-- Arbitrary-run FIFO correctness; no loss, reordering, or duplication. -/
theorem rvRun_conservation (qs : List (Option α)) (inputs : List (Option α × Bool)) :
    rvEmitted qs inputs ++
        rvContents (inputs.foldl (fun qs i => rvStep qs i.1 i.2) qs) =
      rvContents qs ++ rvAccepted qs inputs := by
  unfold rvEmitted rvAccepted
  apply transferTrace_conservation
  exact fun s i => rvStep_conservation s i.1 i.2

/-- Ready fairness propagates upstream through any finite elastic topology. -/
theorem rv_ready_fair (states : Nat → List (Option α)) (ready : Nat → Bool)
    (fair : RecursFrom start (fun t => ready t = true)) :
    RecursFrom start (fun t => rvReady (states t) (ready t) = true) := by
  intro t ht
  obtain ⟨u, hu, hr⟩ := fair t ht
  exact ⟨u, hu, by simp [hr, rvReady_downstream]⟩

theorem rv_reset_flush (qs : List (Option α)) (input : Option α) (ready : Bool) :
    rvContents (rvNext qs input ready true) = [] := by
  induction qs with
  | nil => rfl
  | cons q rest ih => simpa [rvNext, rvContents] using ih

/-- Backpressure preserves an offered output, including its payload. -/
theorem rv_output_stable (qs : List (Option α)) (input nextInput : Option α)
    (x : α) (hne : 0 < qs.length) (hx : rvOutput qs input = some x) :
    rvOutput (rvStep qs input false) nextInput = some x := by
  induction qs generalizing input nextInput with
  | nil => simp at hne
  | cons q rest ih =>
    cases rest with
    | nil =>
      simp only [rvOutput] at hx
      simp [rvStep, rvReady, rvOutput, hx]
    | cons r rs =>
      exact ih q (if rvReady (q :: r :: rs) false then input else q) (by simp) hx

/-- A blocked nonempty pipeline must already offer a transaction at its output. -/
theorem rv_blocked_has_output (qs : List (Option α)) (input : Option α)
    (ready : Bool) (hne : 0 < qs.length) (blocked : rvReady qs ready = false) :
    ∃ x, rvOutput qs input = some x := by
  induction qs generalizing input with
  | nil => simp at hne
  | cons q rest ih =>
    cases rest with
    | nil => cases q <;> simp_all [rvReady, rvOutput]
    | cons r rs =>
      change (q.isNone || rvReady (r :: rs) ready) = false at blocked
      exact ih q (by simp) (Bool.or_eq_false_iff.mp blocked).2

/-- A valid-responsive sink suffices for recurrent upstream ready when buffered.
Unlike a wire, a nonempty pipeline breaks the two endpoints' circular wait. -/
theorem rv_ready_fair_responsive (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool)
    (nonempty : ∀ t, 0 < (states t).length)
    (response : ∀ t, start ≤ t → ∀ x, rvOutput (states t) (input t) = some x →
      EventuallyFrom t (fun u => ready u = true)) :
    RecursFrom start (fun t => rvReady (states t) (ready t) = true) := by
  intro t ht
  by_cases hr : rvReady (states t) (ready t) = true
  · exact ⟨t, Nat.le_refl _, hr⟩
  · obtain ⟨x, hx⟩ := rv_blocked_has_output (states t) (input t) (ready t)
      (nonempty t) (Bool.eq_false_iff.mpr hr)
    obtain ⟨u, hu, hr⟩ := response t ht x hx
    exact ⟨u, hu, by simp [hr, rvReady_downstream]⟩

/-- Every stored transaction eventually exits under a valid-responsive sink.
This quantifies over depth, data, time, and arbitrary intervening input traffic. -/
theorem rv_stored_progress_responsive {depth index start : Nat} {x : α}
    (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool)
    (shape : ∀ t, (states t).length = depth)
    (step : ∀ t, states (t + 1) = rvStep (states t) (input t) (ready t))
    (response : ∀ t, start ≤ t → ∀ x, rvOutput (states t) (input t) = some x →
      EventuallyFrom t (fun u => ready u = true))
    (hx : (states start)[index]? = some (some x)) :
    ∃ t, start ≤ t ∧ rvOutput (states t) (input t) = some x ∧ ready t = true := by
  induction depth generalizing states input start index with
  | zero =>
    have hempty : states start = [] := List.eq_nil_of_length_eq_zero (shape start)
    simp [hempty] at hx
  | succ depth ih =>
    have consShape (t : Nat) :
        states t = (states t).headD none :: (states t).tail := by
      cases hs : states t with
      | nil => have := shape t; simp [hs] at this
      | cons q rest => rfl
    have tailShape (t : Nat) : ((states t).tail).length = depth := by
      simp [List.length_tail, shape]
    have tailStep (t : Nat) : (states (t + 1)).tail =
        rvStep (states t).tail ((states t).headD none) (ready t) := by
      rw [step, rvStep_tail]
    have liftOutput (t : Nat) :
        rvOutput (states t) (input t) =
          rvOutput (states t).tail ((states t).headD none) := by
      rw [consShape t]
      rfl
    have tailResponse (t : Nat) (ht : start ≤ t) (x : α)
        (hx : rvOutput (states t).tail ((states t).headD none) = some x) :
        EventuallyFrom t (fun u => ready u = true) :=
      response t ht x ((liftOutput t).trans hx)
    cases index with
    | succ index =>
      have hxtail : ((states start).tail)[index]? = some (some x) := by
        rw [consShape start] at hx
        exact hx
      obtain ⟨t, ht, hout, hr⟩ := ih (fun t => (states t).tail)
        (fun t => (states t).headD none) tailShape tailStep tailResponse hxtail
      exact ⟨t, ht, (liftOutput t).trans hout, hr⟩
    | zero =>
      have hhead : (states start).headD none = some x := by
        rw [consShape start] at hx
        exact Option.some.inj hx
      have opportunity : EventuallyFrom start
          (fun t => rvReady (states t).tail (ready t) = true) := by
        cases depth with
        | zero =>
          have hempty : (states start).tail = [] :=
            List.eq_nil_of_length_eq_zero (tailShape start)
          obtain ⟨r, hrstart, hr⟩ := response start (Nat.le_refl _) x (by
            rw [liftOutput start, hempty, rvOutput, hhead])
          have hempty' : (states r).tail = [] :=
            List.eq_nil_of_length_eq_zero (tailShape r)
          exact ⟨r, hrstart, by simpa [hempty', rvReady] using hr⟩
        | succ depth =>
          exact rv_ready_fair_responsive (fun t => (states t).tail)
            (fun t => (states t).headD none) ready
            (fun t => by rw [tailShape]; omega) tailResponse start (Nat.le_refl _)
      obtain ⟨r, hrstart, hropen⟩ := opportunity
      have hold (t : Nat) (h : (states t).headD none = some x)
          (blocked : ¬rvReady (states t).tail (ready t) = true) :
          (states (t + 1)).headD none = some x := by
        rw [step, consShape t]
        simp only [rvStep, List.headD_cons, h, rvReady, Option.isNone_some,
          Bool.false_or, Bool.eq_false_iff.mpr blocked, Bool.false_eq_true, ite_false]
      obtain ⟨t, ht, _, hxhead, hready⟩ := stable_until_event
        (fun t => (states t).headD none = some x)
        (fun t => rvReady (states t).tail (ready t) = true) hold hhead
        (show rvReady (states (start + (r - start))).tail
            (ready (start + (r - start))) = true from by
          simpa [Nat.add_sub_of_le hrstart] using hropen)
      cases depth with
      | zero =>
        have hempty : (states t).tail = [] :=
          List.eq_nil_of_length_eq_zero (tailShape t)
        refine ⟨t, ht, ?_, ?_⟩
        · rw [consShape t, rvOutput, hempty, rvOutput, hxhead]
        · simpa [hempty, rvReady] using hready
      | succ depth =>
        have inserted : ((states (t + 1)).tail)[0]? = some (some x) := by
          rw [tailStep]
          have hlen := tailShape t
          cases hs : (states t).tail with
          | nil => simp [hs] at hlen
          | cons q rest =>
            have hr' : rvReady (q :: rest) (ready t) = true := by
              simpa only [hs] using hready
            simp only [rvStep, List.getElem?_cons_zero, hr', ite_true, hxhead]
        obtain ⟨u, hu, hout, hr⟩ := ih (fun t => (states t).tail)
          (fun t => (states t).headD none) tailShape tailStep
          (fun k hk => tailResponse k (by omega)) inserted
        exact ⟨u, by omega, (liftOutput u).trans hout, hr⟩

/-- Recurring ready is a sufficient, but stronger, fairness contract. -/
theorem rv_stored_progress {depth index start : Nat} {x : α}
    (states : Nat → List (Option α)) (input : Nat → Option α) (ready : Nat → Bool)
    (shape : ∀ t, (states t).length = depth)
    (step : ∀ t, states (t + 1) = rvStep (states t) (input t) (ready t))
    (fair : RecursFrom start (fun t => ready t = true))
    (hx : (states start)[index]? = some (some x)) :
    ∃ t, start ≤ t ∧ rvOutput (states t) (input t) = some x ∧ ready t = true :=
  rv_stored_progress_responsive states input ready shape step (fun t ht _ _ => fair t ht) hx

/-- Acceptance into a nonempty pipeline leads to eventual output acceptance. -/
theorem rv_accepted_progress_responsive (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool)
    (shape : ∀ t, (states t).length = depth)
    (step : ∀ t, states (t + 1) = rvStep (states t) (input t) (ready t))
    (response : ∀ t, start ≤ t → ∀ x, rvOutput (states t) (input t) = some x →
      EventuallyFrom t (fun u => ready u = true))
    (hne : 0 < depth) (hx : input start = some x)
    (accept : rvReady (states start) (ready start) = true) :
    ∃ t, start < t ∧ rvOutput (states t) (input t) = some x ∧ ready t = true := by
  have inserted : (states (start + 1))[0]? = some (some x) := by
    rw [step]
    have hlen := shape start
    cases hs : states start with
    | nil => simp [hs] at hlen; omega
    | cons q rest => simp [rvStep, ← hs, accept, hx]
  obtain ⟨t, ht, hout, hr⟩ := rv_stored_progress_responsive states input ready shape step
    (fun k hk => response k (by omega)) inserted
  exact ⟨t, by omega, hout, hr⟩

theorem rv_accepted_progress (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool)
    (shape : ∀ t, (states t).length = depth)
    (step : ∀ t, states (t + 1) = rvStep (states t) (input t) (ready t))
    (fair : RecursFrom start (fun t => ready t = true))
    (hne : 0 < depth) (hx : input start = some x)
    (accept : rvReady (states start) (ready start) = true) :
    ∃ t, start < t ∧ rvOutput (states t) (input t) = some x ∧ ready t = true :=
  rv_accepted_progress_responsive states input ready shape step
    (fun t ht _ _ => fair t ht) hne hx accept

def rvUpstreamTrace (states : Nat → List (Option α)) (input : Nat → Option α)
    (ready : Nat → Bool) : RVTrace (Option α) :=
  ⟨fun t => (input t).isSome, fun t => rvReady (states t) (ready t),
    fun _ => false, input⟩

/-- Nonempty elastic buffering safely composes ready-waiting sources with
valid-waiting sinks, without requiring the sink to assert ready independently. -/
theorem rv_buffered_waiting_progress (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool)
    (shape : ∀ t, (states t).length = depth) (hne : 0 < depth)
    (step : ∀ t, states (t + 1) = rvStep (states t) (input t) (ready t))
    (holds : (rvUpstreamTrace states input ready).HoldsOffer)
    (source : (rvUpstreamTrace states input ready).SourceResponds .waitForReady start)
    (response : ∀ t, start ≤ t → ∀ x, rvOutput (states t) (input t) = some x →
      EventuallyFrom t (fun u => ready u = true)) :
    ∃ accepted delivered x, start ≤ accepted ∧ accepted < delivered ∧
      input accepted = some x ∧ rvReady (states accepted) (ready accepted) = true ∧
      rvOutput (states delivered) (input delivered) = some x ∧ ready delivered = true := by
  have fair := rv_ready_fair_responsive states input ready
    (fun t => by rw [shape]; exact hne) response
  obtain ⟨a, ha, _, hv, hr⟩ := rv_compatible_progress
    (rvUpstreamTrace states input ready) holds (fun _ _ => rfl)
    (source := .waitForReady) (sink := .independent) (Or.inr rfl) source
    (fun t ht _ => fair t ht)
  have hx : ∃ x, input a = some x := by
    cases hi : input a with
    | none => simp [rvUpstreamTrace, hi] at hv
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x, hx⟩ := hx
  obtain ⟨d, had, hout, hd⟩ := rv_accepted_progress_responsive states input ready
    shape step (fun t ht => response t (by omega)) hne hx hr
  exact ⟨a, d, x, ha, had, hx, hr, hout, hd⟩

/-- Each stage applies its function only when advancing, never while stalled. -/
def rvComputeStep {α : Type} : List (Option α) → Option α → Bool →
    (Nat → α → α) → List (Option α)
  | [], _, _, _ => []
  | q :: rest, input, ready, fs =>
    (if rvReady (q :: rest) ready then input.map (fs 0) else q) ::
      rvComputeStep rest q ready (fun i => fs (i + 1))

def rvComputeNext (qs : List (Option α)) (input : Option α) (ready reset : Bool)
    (fs : Nat → α → α) : List (Option α) :=
  if reset then qs.map (fun _ => none) else rvComputeStep qs input ready fs

/-- Normalize occupied slots by their remaining computations. This is a
refinement map, not an inverse: stage functions need not be injective. -/
def rvComplete {α : Type} : List (Option α) → (Nat → α → α) → List (Option α)
  | [], _ => []
  | q :: rest, fs =>
    q.map (pipelineCompose (fun i => fs (i + 1)) rest.length) ::
      rvComplete rest (fun i => fs (i + 1))

theorem rvComputeStep_length (qs : List (Option α)) (input : Option α)
    (ready : Bool) (fs : Nat → α → α) :
    (rvComputeStep qs input ready fs).length = qs.length := by
  induction qs generalizing input fs with
  | nil => rfl
  | cons q rest ih => simp only [rvComputeStep, List.length_cons, ih]

theorem rvComplete_length (qs : List (Option α)) (fs : Nat → α → α) :
    (rvComplete qs fs).length = qs.length := by
  induction qs generalizing fs with
  | nil => rfl
  | cons q rest ih => simp only [rvComplete, List.length_cons, ih]

theorem rvComplete_ready (qs : List (Option α)) (fs : Nat → α → α) (ready : Bool) :
    rvReady (rvComplete qs fs) ready = rvReady qs ready := by
  induction qs generalizing fs with
  | nil => rfl
  | cons q rest ih => cases q <;> simp [rvComplete, rvReady, ih]

theorem rvComplete_output (qs : List (Option α)) (fs : Nat → α → α)
    (input : Option α) :
    rvOutput (rvComplete qs fs) (input.map (pipelineCompose fs qs.length)) =
      rvOutput qs input := by
  induction qs generalizing fs input with
  | nil => cases input <;> rfl
  | cons q rest ih =>
    simpa only [rvComplete, rvOutput] using ih (fun i => fs (i + 1)) q

/-- The transformed pipeline refines an identity elastic pipeline carrying
completed results. All stages still read their predecessors' old values. -/
theorem rvComputeStep_refines (qs : List (Option α)) (input : Option α)
    (ready : Bool) (fs : Nat → α → α) :
    rvComplete (rvComputeStep qs input ready fs) fs =
      rvStep (rvComplete qs fs) (input.map (pipelineCompose fs qs.length)) ready := by
  induction qs generalizing input fs with
  | nil => rfl
  | cons q rest ih =>
    have hready : rvReady
        (q.map (pipelineCompose (fun i => fs (i + 1)) rest.length) ::
          rvComplete rest (fun i => fs (i + 1))) ready = rvReady (q :: rest) ready := by
      exact rvComplete_ready (q :: rest) fs ready
    simp only [rvComputeStep, rvComplete, rvStep, rvComputeStep_length,
      List.length_cons, hready, ih]
    congr 1
    split
    · cases input <;> rfl
    · rfl

theorem rvComputeNext_refines (qs : List (Option α)) (input : Option α)
    (ready reset : Bool) (fs : Nat → α → α) :
    rvComplete (rvComputeNext qs input ready reset fs) fs =
      rvNext (rvComplete qs fs) (input.map (pipelineCompose fs qs.length)) ready reset := by
  cases reset
  · exact rvComputeStep_refines qs input ready fs
  · induction qs generalizing fs with
    | nil => rfl
    | cons q rest ih => simpa [rvComputeNext, rvNext, rvComplete] using ih (fun i => fs (i + 1))

/-- Backpressured output holds its completed value; it is not recomputed. -/
theorem rvCompute_output_stable (qs : List (Option α)) (input nextInput : Option α)
    (fs : Nat → α → α) (x : α) (hne : 0 < qs.length)
    (hx : rvOutput qs input = some x) :
    rvOutput (rvComputeStep qs input false fs) nextInput = some x := by
  have hout := rvComplete_output (rvComputeStep qs input false fs) fs nextInput
  simp only [rvComputeStep_length, rvComputeStep_refines] at hout
  have h := rv_output_stable (rvComplete qs fs)
    (input.map (pipelineCompose fs qs.length))
    (nextInput.map (pipelineCompose fs qs.length)) x
    (by simpa only [rvComplete_length] using hne)
    (by simpa only [rvComplete_output] using hx)
  exact hout.symm.trans h

def rvComputeAccepted {α : Type} (qs : List (Option α)) (inputs : List (Option α × Bool))
    (fs : Nat → α → α) : List α :=
  transferTrace (fun s i => rvComputeStep s i.1 i.2 fs)
    (fun s i => if rvReady s i.2 then (i.1.map (pipelineCompose fs s.length)).toList else [])
    qs inputs

def rvComputeEmitted {α : Type} (qs : List (Option α)) (inputs : List (Option α × Bool))
    (fs : Nat → α → α) : List α :=
  transferTrace (fun s i => rvComputeStep s i.1 i.2 fs)
    (fun s i => if i.2 then (rvOutput s i.1).toList else []) qs inputs

theorem rvComputeStep_conservation (qs : List (Option α)) (input : Option α)
    (ready : Bool) (fs : Nat → α → α) :
    (if ready then (rvOutput qs input).toList else []) ++
        rvContents (rvComplete (rvComputeStep qs input ready fs) fs) =
      rvContents (rvComplete qs fs) ++
        (if rvReady qs ready then (input.map (pipelineCompose fs qs.length)).toList else []) := by
  simpa only [rvComputeStep_refines, rvComplete_ready, rvComplete_output] using
    rvStep_conservation (rvComplete qs fs) (input.map (pipelineCompose fs qs.length)) ready

/-- Arbitrary reset-free runs preserve FIFO order of fully transformed results.
Duplicate result values are permitted when computations are non-injective. -/
theorem rvComputeRun_conservation (qs : List (Option α))
    (inputs : List (Option α × Bool)) (fs : Nat → α → α) :
    rvComputeEmitted qs inputs fs ++
        rvContents (rvComplete (inputs.foldl (fun qs i => rvComputeStep qs i.1 i.2 fs) qs) fs) =
      rvContents (rvComplete qs fs) ++ rvComputeAccepted qs inputs fs := by
  unfold rvComputeEmitted rvComputeAccepted
  apply transferTrace_conservation (contents := fun s => rvContents (rvComplete s fs))
  exact fun s i => rvComputeStep_conservation s i.1 i.2 fs

/-- Every accepted payload eventually arrives with the full ordered stage
composition, under a valid-responsive sink and a reset-free episode. -/
theorem rvCompute_accepted_progress (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool) (fs : Nat → α → α)
    (shape : ∀ t, (states t).length = depth)
    (step : ∀ t, states (t + 1) = rvComputeStep (states t) (input t) (ready t) fs)
    (response : ∀ t, start ≤ t → ∀ x, rvOutput (states t) (input t) = some x →
      EventuallyFrom t (fun u => ready u = true))
    (hne : 0 < depth) (hx : input start = some x)
    (accept : rvReady (states start) (ready start) = true) :
    ∃ t, start < t ∧
      rvOutput (states t) (input t) = some (pipelineCompose fs depth x) ∧ ready t = true := by
  have output (t : Nat) : rvOutput (rvComplete (states t) fs)
      ((input t).map (pipelineCompose fs depth)) = rvOutput (states t) (input t) := by
    rw [← shape t]
    exact rvComplete_output (states t) fs (input t)
  obtain ⟨t, ht, hout, hr⟩ := rv_accepted_progress_responsive
    (x := pipelineCompose fs depth x)
    (fun t => rvComplete (states t) fs) (fun t => (input t).map (pipelineCompose fs depth)) ready
    (fun t => by rw [rvComplete_length, shape])
    (fun t => by rw [step, rvComputeStep_refines, shape])
    (fun t ht x hx => response t ht x ((output t).symm.trans hx)) hne
    (by simp [hx]) (by simpa only [rvComplete_ready] using accept)
  exact ⟨t, ht, (output t).symm.trans hout, hr⟩

/-- Raw endpoint contracts lift through stage computation refinement: both
waiting endpoints still progress, and the delivered result has the right value. -/
theorem rvCompute_buffered_waiting_progress (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool) (fs : Nat → α → α)
    (shape : ∀ t, (states t).length = depth) (hne : 0 < depth)
    (step : ∀ t, states (t + 1) = rvComputeStep (states t) (input t) (ready t) fs)
    (holds : (rvUpstreamTrace states input ready).HoldsOffer)
    (source : (rvUpstreamTrace states input ready).SourceResponds .waitForReady start)
    (response : ∀ t, start ≤ t → ∀ x, rvOutput (states t) (input t) = some x →
      EventuallyFrom t (fun u => ready u = true)) :
    ∃ accepted delivered x, start ≤ accepted ∧ accepted < delivered ∧
      input accepted = some x ∧ rvReady (states accepted) (ready accepted) = true ∧
      rvOutput (states delivered) (input delivered) = some (pipelineCompose fs depth x) ∧
      ready delivered = true := by
  have output (t : Nat) : rvOutput (rvComplete (states t) fs)
      ((input t).map (pipelineCompose fs depth)) = rvOutput (states t) (input t) := by
    rw [← shape t]
    exact rvComplete_output (states t) fs (input t)
  have holds' : (rvUpstreamTrace (fun t => rvComplete (states t) fs)
      (fun t => (input t).map (pipelineCompose fs depth)) ready).HoldsOffer := by
    intro t hreset hreset' hv hr
    obtain ⟨hv', hd⟩ := holds t hreset hreset'
      (by simpa [rvUpstreamTrace] using hv)
      (by simpa [rvUpstreamTrace, rvComplete_ready] using hr)
    constructor
    · simpa [rvUpstreamTrace] using hv'
    · exact congrArg (Option.map (pipelineCompose fs depth)) hd
  have source' : (rvUpstreamTrace (fun t => rvComplete (states t) fs)
      (fun t => (input t).map (pipelineCompose fs depth)) ready).SourceResponds
        .waitForReady start := by
    simpa [rvUpstreamTrace, RVTrace.SourceResponds, RVTrace.Pending,
      RVTrace.Transfer, rvComplete_ready] using source
  obtain ⟨a, d, y, ha, had, hin, hr, hout, hd⟩ := rv_buffered_waiting_progress
    (fun t => rvComplete (states t) fs) (fun t => (input t).map (pipelineCompose fs depth)) ready
    (fun t => by rw [rvComplete_length, shape]) hne
    (fun t => by rw [step, rvComputeStep_refines, shape]) holds' source'
    (fun t ht x hx => response t ht x ((output t).symm.trans hx))
  obtain ⟨x, hx, hy⟩ : ∃ x, input a = some x ∧ pipelineCompose fs depth x = y := by
    cases hi : input a with
    | none => simp [hi] at hin
    | some x => exact ⟨x, rfl, Option.some.inj (by simpa [hi] using hin)⟩
  exact ⟨a, d, x, ha, had, hx, by simpa only [rvComplete_ready] using hr,
    (output d).symm.trans (by simpa [hy] using hout), hd⟩

/-- Inclusive response deadline, measured in sampled clock cycles. Zero means
the response must already be present at the starting sample. -/
def Within (start bound : Nat) (p : Nat → Prop) : Prop :=
  ∃ t, start ≤ t ∧ t ≤ start + bound ∧ p t

/-- An input event, not necessarily a sampling edge. Reset is synchronous. -/
structure RVEvent (α : Type) where
  clock : Bool
  reset : Bool
  input : Option α
  ready : Bool

/-- Clock history is updated on every event; payload state only on rising edges. -/
def rvEventNext (state : Bool × List (Option α)) (event : RVEvent α) :
    Bool × List (Option α) :=
  (event.clock, if state.1 = false ∧ event.clock = true then
    rvNext state.2 event.input event.ready event.reset else state.2)

theorem rvEventNext_history (state : Bool × List (Option α)) (event : RVEvent α) :
    (rvEventNext state event).1 = event.clock := rfl

/-- Asynchronous reset adds reset history and assertion-triggered flushing. -/
def rvAsyncEventNext (state : (Bool × Bool) × List (Option α)) (event : RVEvent α) :
    (Bool × Bool) × List (Option α) :=
  ((event.clock, event.reset),
    if (state.1.1 = false ∧ event.clock = true) ∨
        (state.1.2 = false ∧ event.reset = true) then
      rvNext state.2 event.input event.ready event.reset else state.2)

/-- Reset masks the interface immediately, even for an inconsistent raw state. -/
def rvAsyncObserve (qs : List (Option α)) (reset : Bool) : List (Option α) :=
  if reset then List.replicate qs.length none else qs

theorem rvAsyncObserve_reset (qs : List (Option α)) :
    rvContents (rvAsyncObserve qs true) = [] := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simpa [rvAsyncObserve, rvContents, List.replicate_succ] using ih

theorem rvAsyncEventNext_assert (state : (Bool × Bool) × List (Option α))
    (event : RVEvent α) (history : state.1.2 = false) (reset : event.reset = true) :
    (rvAsyncEventNext state event).2 = List.replicate state.2.length none := by
  simp [rvAsyncEventNext, history, reset, rvNext, List.map_const']

/-- Releasing reset without a clock edge preserves the cleared transaction state. -/
theorem rvAsyncEventNext_release (state : (Bool × Bool) × List (Option α))
    (asserted released : RVEvent α) (history : state.1.2 = false)
    (ha : asserted.reset = true) (hr : released.reset = false)
    (clock : released.clock = asserted.clock) :
    (rvAsyncEventNext (rvAsyncEventNext state asserted) released).2 =
      List.replicate state.2.length none := by
  have cleared := rvAsyncEventNext_assert state asserted history ha
  simpa [rvAsyncEventNext, ha, hr, clock] using cleared

def RVTrace.SourceWithin (tr : RVTrace α) (policy : RVSourcePolicy)
    (start bound : Nat) : Prop :=
  match policy with
  | .independent => Within start bound (fun t => tr.valid t = true)
  | .waitForReady => ∀ t, start ≤ t → tr.Pending start t → tr.ready t = true →
      Within t bound (fun u => tr.valid u = true)

def RVTrace.SinkWithin (tr : RVTrace α) (policy : RVSinkPolicy)
    (start bound : Nat) : Prop :=
  match policy with
  | .independent => ∀ t, start ≤ t → tr.Pending start t →
      Within t bound (fun u => tr.ready u = true)
  | .waitForValid => ∀ t, start ≤ t → tr.Pending start t → tr.valid t = true →
      Within t bound (fun u => tr.ready u = true)

/-- Finite endpoint response bounds give a finite handshake bound. Obligations
end with this transaction episode, just as in the eventual contracts. -/
theorem rv_compatible_deadline (tr : RVTrace α) (holds : tr.HoldsOffer)
    (resetFree : tr.ResetFreeFrom start) (compatible : RVCompatible source sink)
    (hs : tr.SourceWithin source start sourceBound)
    (hr : tr.SinkWithin sink start sinkBound) :
    Within start (sourceBound + 2 * sinkBound) tr.Transfer := by
  by_cases done : Within start (sourceBound + 2 * sinkBound) tr.Transfer
  · exact done
  have pending (t : Nat) (ht : t ≤ start + sourceBound + 2 * sinkBound) :
      tr.Pending start t := by
    intro u hu hut hfire
    exact done ⟨u, hu, by omega, hfire⟩
  have offered (t : Nat) (ht : start ≤ t)
      (deadline : t ≤ start + sourceBound + sinkBound) (hv : tr.valid t = true)
      (hready : Within t sinkBound (fun u => tr.ready u = true)) :
      Within start (sourceBound + 2 * sinkBound) tr.Transfer := by
    obtain ⟨u, htu, hdeadline, hu⟩ := hready
    obtain ⟨v, htv, hvu, hfire, _⟩ := rv_offer_progress tr holds
      (fun k hk => resetFree k (by omega)) hv
      (show tr.ready (t + (u - t)) = true from by
        simpa [Nat.add_sub_of_le htu] using hu)
    rw [Nat.add_sub_of_le htu] at hvu
    exact ⟨v, by omega, by omega, hfire⟩
  cases source with
  | independent =>
    obtain ⟨t, ht, deadline, hv⟩ := hs
    have hp := pending t (by omega)
    cases sink with
    | independent => exact offered t ht (by omega) hv (hr t ht hp)
    | waitForValid => exact offered t ht (by omega) hv (hr t ht hp hv)
  | waitForReady =>
    have hind : sink = .independent := by
      rcases compatible with h | h
      · contradiction
      · exact h
    subst sink
    obtain ⟨r, hrstart, hrdeadline, hready⟩ :=
      hr start (Nat.le_refl _) (pending start (by omega))
    obtain ⟨t, hrt, htdeadline, hv⟩ := hs r hrstart (pending r (by omega)) hready
    exact offered t (by omega) (by omega) hv
      (hr t (by omega) (pending t (by omega)))

def RVBoundedResponse (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool) (start bound : Nat) : Prop :=
  ∀ t, start ≤ t → ∀ x, rvOutput (states t) (input t) = some x →
    Within t bound (fun u => ready u = true)

/-- Empty space or a bounded consumer response creates upstream readiness. -/
theorem rv_ready_within (states : Nat → List (Option α)) (input : Nat → Option α)
    (ready : Nat → Bool) (nonempty : ∀ t, 0 < (states t).length)
    (response : RVBoundedResponse states input ready start bound) :
    Within start bound (fun t => rvReady (states t) (ready t) = true) := by
  by_cases hr : rvReady (states start) (ready start) = true
  · exact ⟨start, Nat.le_refl _, by omega, hr⟩
  · obtain ⟨x, hx⟩ := rv_blocked_has_output (states start) (input start) (ready start)
      (nonempty start) (Bool.eq_false_iff.mpr hr)
    obtain ⟨t, ht, deadline, hr⟩ := response start (Nat.le_refl _) x hx
    exact ⟨t, ht, deadline, by simp [hr, rvReady_downstream]⟩

/-- An upstream stored payload is emitted strictly before depth*(bound+1)
cycles have elapsed, allowing arbitrary intervening traffic and stalls. -/
theorem rv_head_deadline {depth start bound : Nat} {x : α}
    (states : Nat → List (Option α)) (input : Nat → Option α) (ready : Nat → Bool)
    (shape : ∀ t, (states t).length = depth)
    (step : ∀ t, states (t + 1) = rvStep (states t) (input t) (ready t))
    (response : RVBoundedResponse states input ready start bound)
    (hx : (states start).headD none = some x) :
    ∃ t, start ≤ t ∧ t < start + depth * (bound + 1) ∧
      rvOutput (states t) (input t) = some x ∧ ready t = true := by
  induction depth generalizing states input start with
  | zero =>
    have hempty := List.eq_nil_of_length_eq_zero (shape start)
    simp [hempty] at hx
  | succ depth ih =>
    have consShape (t : Nat) :
        states t = (states t).headD none :: (states t).tail := by
      cases hs : states t with
      | nil => have := shape t; simp [hs] at this
      | cons q rest => rfl
    have tailShape (t : Nat) : (states t).tail.length = depth := by
      simp [List.length_tail, shape]
    have tailStep (t : Nat) : (states (t + 1)).tail =
        rvStep (states t).tail ((states t).headD none) (ready t) := by
      rw [step, rvStep_tail]
    have output (t : Nat) : rvOutput (states t) (input t) =
        rvOutput (states t).tail ((states t).headD none) := by
      rw [consShape t]
      rfl
    have tailResponse : RVBoundedResponse (fun t => (states t).tail)
        (fun t => (states t).headD none) ready start bound :=
      fun t ht y hy => response t ht y ((output t).trans hy)
    have opportunity : Within start bound
        (fun t => rvReady (states t).tail (ready t) = true) := by
      cases depth with
      | zero =>
        have hempty : (states start).tail = [] :=
          List.eq_nil_of_length_eq_zero (tailShape start)
        obtain ⟨t, ht, hdeadline, hr⟩ := response start (Nat.le_refl _) x (by
          rw [output start, hempty, rvOutput, hx])
        have hempty' : (states t).tail = [] :=
          List.eq_nil_of_length_eq_zero (tailShape t)
        exact ⟨t, ht, hdeadline, by simpa [hempty', rvReady] using hr⟩
      | succ depth =>
        exact rv_ready_within (fun t => (states t).tail)
          (fun t => (states t).headD none) ready
          (fun t => by rw [tailShape]; omega) tailResponse
    obtain ⟨r, hrstart, hrdeadline, hropen⟩ := opportunity
    have hold (t : Nat) (h : (states t).headD none = some x)
        (blocked : ¬rvReady (states t).tail (ready t) = true) :
        (states (t + 1)).headD none = some x := by
      rw [step, consShape t]
      simp only [rvStep, List.headD_cons, h, rvReady, Option.isNone_some,
        Bool.false_or, Bool.eq_false_iff.mpr blocked, Bool.false_eq_true, ite_false]
    obtain ⟨t, ht, htr, hxhead, hready⟩ := stable_until_event
      (fun t => (states t).headD none = some x)
      (fun t => rvReady (states t).tail (ready t) = true) hold hx
      (show rvReady (states (start + (r - start))).tail
          (ready (start + (r - start))) = true from by
        simpa [Nat.add_sub_of_le hrstart] using hropen)
    have hdeadline : t ≤ start + bound := by
      rw [Nat.add_sub_of_le hrstart] at htr
      omega
    cases depth with
    | zero =>
      have hempty : (states t).tail = [] :=
        List.eq_nil_of_length_eq_zero (tailShape t)
      refine ⟨t, ht, by simp; omega, ?_, ?_⟩
      · rw [output t, hempty, rvOutput, hxhead]
      · simpa [hempty, rvReady] using hready
    | succ depth =>
      have inserted : (states (t + 1)).tail.headD none = some x := by
        rw [tailStep]
        have hlen := tailShape t
        cases hs : (states t).tail with
        | nil => simp [hs] at hlen
        | cons q rest =>
          have hr' : rvReady (q :: rest) (ready t) = true := by simpa only [hs] using hready
          simp only [rvStep, List.headD_cons, hr', ite_true, hxhead]
      obtain ⟨u, hu, hudeadline, hout, hr⟩ := ih (fun t => (states t).tail)
        (fun t => (states t).headD none) tailShape tailStep
        (fun k hk => tailResponse k (by omega)) inserted
      refine ⟨u, by omega, ?_, (output u).trans hout, hr⟩
      simp only [Nat.succ_mul] at hudeadline ⊢
      omega

/-- An accepted payload is delivered within depth*(bound+1) cycles. With
zero consumer delay, the deadline is exactly the usual pipeline depth. -/
theorem rv_accepted_deadline (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool)
    (shape : ∀ t, (states t).length = depth)
    (step : ∀ t, states (t + 1) = rvStep (states t) (input t) (ready t))
    (response : RVBoundedResponse states input ready start bound)
    (hne : 0 < depth) (hx : input start = some x)
    (accept : rvReady (states start) (ready start) = true) :
    ∃ t, start < t ∧ t ≤ start + depth * (bound + 1) ∧
      rvOutput (states t) (input t) = some x ∧ ready t = true := by
  have inserted : (states (start + 1)).headD none = some x := by
    rw [step]
    have hlen := shape start
    cases hs : states start with
    | nil => simp [hs] at hlen; omega
    | cons q rest => simp [rvStep, ← hs, accept, hx]
  obtain ⟨t, ht, deadline, hout, hr⟩ := rv_head_deadline states input ready shape step
    (fun k hk => response k (by omega)) inserted
  exact ⟨t, by omega, by omega, hout, hr⟩

/-- Bounded launch and bounded consumption compose through a nonempty buffer,
including ready-waiting producers and valid-waiting consumers. -/
theorem rv_buffered_deadline (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool)
    (shape : ∀ t, (states t).length = depth) (hne : 0 < depth)
    (step : ∀ t, states (t + 1) = rvStep (states t) (input t) (ready t))
    (holds : (rvUpstreamTrace states input ready).HoldsOffer)
    (source : (rvUpstreamTrace states input ready).SourceWithin .waitForReady start sourceBound)
    (response : RVBoundedResponse states input ready start sinkBound) :
    ∃ a d x, start ≤ a ∧ a ≤ start + sourceBound + 2 * sinkBound ∧
      a < d ∧ d ≤ start + sourceBound + 2 * sinkBound + depth * (sinkBound + 1) ∧
      input a = some x ∧ rvReady (states a) (ready a) = true ∧
      rvOutput (states d) (input d) = some x ∧ ready d = true := by
  have upstream (t : Nat) (ht : start ≤ t) :
      Within t sinkBound (fun u => rvReady (states u) (ready u) = true) :=
    rv_ready_within states input ready (fun u => by rw [shape]; exact hne)
      (fun k hk => response k (by omega))
  obtain ⟨a, ha, adeadline, _, hv, hr⟩ := rv_compatible_deadline
    (rvUpstreamTrace states input ready) holds (fun _ _ => rfl)
    (source := .waitForReady) (sink := .independent) (Or.inr rfl) source
    (fun t ht _ => upstream t ht)
  obtain ⟨x, hx⟩ : ∃ x, input a = some x := by
    cases hi : input a with
    | none => simp [rvUpstreamTrace, hi] at hv
    | some x => exact ⟨x, rfl⟩
  obtain ⟨d, had, ddeadline, hout, hd⟩ := rv_accepted_deadline states input ready
    shape step (fun k hk => response k (by omega)) hne hx hr
  exact ⟨a, d, x, ha, by omega, had, by omega, hx, hr, hout, hd⟩

/-- Computation-aware delivery reuses the same deadline by state refinement. -/
theorem rvCompute_accepted_deadline (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool) (fs : Nat → α → α)
    (shape : ∀ t, (states t).length = depth)
    (step : ∀ t, states (t + 1) = rvComputeStep (states t) (input t) (ready t) fs)
    (response : RVBoundedResponse states input ready start bound)
    (hne : 0 < depth) (hx : input start = some x)
    (accept : rvReady (states start) (ready start) = true) :
    ∃ t, start < t ∧ t ≤ start + depth * (bound + 1) ∧
      rvOutput (states t) (input t) = some (pipelineCompose fs depth x) ∧ ready t = true := by
  have output (t : Nat) : rvOutput (rvComplete (states t) fs)
      ((input t).map (pipelineCompose fs depth)) = rvOutput (states t) (input t) := by
    rw [← shape t]
    exact rvComplete_output (states t) fs (input t)
  obtain ⟨t, ht, deadline, hout, hr⟩ := rv_accepted_deadline
    (x := pipelineCompose fs depth x)
    (fun t => rvComplete (states t) fs) (fun t => (input t).map (pipelineCompose fs depth)) ready
    (fun t => by rw [rvComplete_length, shape])
    (fun t => by rw [step, rvComputeStep_refines, shape])
    (fun t ht y hy => response t ht y ((output t).symm.trans hy)) hne
    (by simp [hx]) (by simpa only [rvComplete_ready] using accept)
  exact ⟨t, ht, deadline, (output t).symm.trans hout, hr⟩

/-- Bounded raw-endpoint launch delivers the fully composed stage result. -/
theorem rvCompute_buffered_deadline (states : Nat → List (Option α))
    (input : Nat → Option α) (ready : Nat → Bool) (fs : Nat → α → α)
    (shape : ∀ t, (states t).length = depth) (hne : 0 < depth)
    (step : ∀ t, states (t + 1) = rvComputeStep (states t) (input t) (ready t) fs)
    (holds : (rvUpstreamTrace states input ready).HoldsOffer)
    (source : (rvUpstreamTrace states input ready).SourceWithin .waitForReady start sourceBound)
    (response : RVBoundedResponse states input ready start sinkBound) :
    ∃ a d x, start ≤ a ∧ a ≤ start + sourceBound + 2 * sinkBound ∧
      a < d ∧ d ≤ start + sourceBound + 2 * sinkBound + depth * (sinkBound + 1) ∧
      input a = some x ∧ rvReady (states a) (ready a) = true ∧
      rvOutput (states d) (input d) = some (pipelineCompose fs depth x) ∧
      ready d = true := by
  have output (t : Nat) : rvOutput (rvComplete (states t) fs)
      ((input t).map (pipelineCompose fs depth)) = rvOutput (states t) (input t) := by
    rw [← shape t]
    exact rvComplete_output (states t) fs (input t)
  have holds' : (rvUpstreamTrace (fun t => rvComplete (states t) fs)
      (fun t => (input t).map (pipelineCompose fs depth)) ready).HoldsOffer := by
    intro t hreset hreset' hv hr
    obtain ⟨hv', hd⟩ := holds t hreset hreset'
      (by simpa [rvUpstreamTrace] using hv)
      (by simpa [rvUpstreamTrace, rvComplete_ready] using hr)
    constructor
    · simpa [rvUpstreamTrace] using hv'
    · exact congrArg (Option.map (pipelineCompose fs depth)) hd
  have source' : (rvUpstreamTrace (fun t => rvComplete (states t) fs)
      (fun t => (input t).map (pipelineCompose fs depth)) ready).SourceWithin
        .waitForReady start sourceBound := by
    simpa [rvUpstreamTrace, RVTrace.SourceWithin, RVTrace.Pending,
      RVTrace.Transfer, rvComplete_ready] using source
  obtain ⟨a, d, y, ha, adeadline, had, ddeadline, hin, hr, hout, hd⟩ := rv_buffered_deadline
    (fun t => rvComplete (states t) fs) (fun t => (input t).map (pipelineCompose fs depth)) ready
    (fun t => by rw [rvComplete_length, shape]) hne
    (fun t => by rw [step, rvComputeStep_refines, shape]) holds' source'
    (fun t ht x hx => response t ht x ((output t).symm.trans hx))
  obtain ⟨x, hx, hy⟩ : ∃ x, input a = some x ∧ pipelineCompose fs depth x = y := by
    cases hi : input a with
    | none => simp [hi] at hin
    | some x => exact ⟨x, rfl, Option.some.inj (by simpa [hi] using hin)⟩
  exact ⟨a, d, x, ha, adeadline, had, ddeadline, hx,
    by simpa only [rvComplete_ready] using hr,
    (output d).symm.trans (by simpa [hy] using hout), hd⟩

/-- Delivery indices count sampling edges, regardless of intervening events.
All active edges must be enumerated, and reset must be absent at these edges. -/
theorem rv_event_accepted_deadline (states : Nat → Bool × List (Option α))
    (events : Nat → RVEvent α) (sample : Nat → Nat)
    (step : ∀ t, states (t + 1) = rvEventNext (states t) (events t))
    (increasing : ∀ n, sample n < sample (n + 1))
    (active : ∀ n, (states (sample n)).1 = false ∧ (events (sample n)).clock = true)
    (complete : ∀ n t, sample n < t → t < sample (n + 1) →
      ¬((states t).1 = false ∧ (events t).clock = true))
    (resetFree : ∀ n, (events (sample n)).reset = false)
    (shape : ∀ n, (states (sample n)).2.length = depth)
    (response : RVBoundedResponse (fun n => (states (sample n)).2)
      (fun n => (events (sample n)).input) (fun n => (events (sample n)).ready) start bound)
    (hne : 0 < depth) (hx : (events (sample start)).input = some x)
    (accept : rvReady (states (sample start)).2 (events (sample start)).ready = true) :
    ∃ n, start < n ∧ n ≤ start + depth * (bound + 1) ∧
      rvOutput (states (sample n)).2 (events (sample n)).input = some x ∧
      (events (sample n)).ready = true := by
  have evolution := sampled_steps (fun t => (states t).2) events
    (fun t => (states t).1 = false ∧ (events t).clock = true) sample
    (fun qs e => rvNext qs e.input e.ready e.reset) increasing active complete
    (fun t ht => by rw [step]; simp [rvEventNext, ht])
    (fun t ht => by rw [step]; simp [rvEventNext, ht])
  exact rv_accepted_deadline _ _ _ shape
    (fun n => by simpa [resetFree, rvNext] using evolution n) response hne hx accept

/-- Recovery episodes exclude reset at every event, not merely sampling edges:
an intervening asynchronous assertion cancels pending transactions. -/
theorem rv_async_event_accepted_deadline (states : Nat → (Bool × Bool) × List (Option α))
    (events : Nat → RVEvent α) (sample : Nat → Nat)
    (step : ∀ t, states (t + 1) = rvAsyncEventNext (states t) (events t))
    (increasing : ∀ n, sample n < sample (n + 1))
    (active : ∀ n, (states (sample n)).1.1 = false ∧ (events (sample n)).clock = true)
    (complete : ∀ n t, sample n < t → t < sample (n + 1) →
      ¬((states t).1.1 = false ∧ (events t).clock = true))
    (resetFree : ∀ t, (events t).reset = false)
    (shape : ∀ n, (states (sample n)).2.length = depth)
    (response : RVBoundedResponse (fun n => (states (sample n)).2)
      (fun n => (events (sample n)).input) (fun n => (events (sample n)).ready) start bound)
    (hne : 0 < depth) (hx : (events (sample start)).input = some x)
    (accept : rvReady (states (sample start)).2 (events (sample start)).ready = true) :
    ∃ n, start < n ∧ n ≤ start + depth * (bound + 1) ∧
      rvOutput (states (sample n)).2 (events (sample n)).input = some x ∧
      (events (sample n)).ready = true := by
  have evolution := sampled_steps (fun t => (states t).2) events
    (fun t => (states t).1.1 = false ∧ (events t).clock = true) sample
    (fun qs e => rvNext qs e.input e.ready e.reset) increasing active complete
    (fun t ht => by rw [step]; simp [rvAsyncEventNext, resetFree, ht])
    (fun t ht => by rw [step]; simp [rvAsyncEventNext, resetFree, ht])
  exact rv_accepted_deadline _ _ _ shape
    (fun n => by simpa [resetFree, rvNext] using evolution n) response hne hx accept

/-- A fixed topology of pure stages with genuinely different payload types.
The intermediate type is retained, not encoded into a shared sum or bit width. -/
inductive RVStages : Type → Type → Type 1 where
  | done {α : Type} : RVStages α α
  | stage {α β γ : Type} (compute : α → β) (rest : RVStages β γ) : RVStages α γ

namespace RVStages

def Slots : RVStages α β → Type
  | .done => Unit
  | .stage (β := γ) _ rest => Option γ × rest.Slots

def depth : RVStages α β → Nat
  | .done => 0
  | .stage _ rest => rest.depth + 1

def eval : RVStages α β → α → β
  | .done, x => x
  | .stage f rest, x => rest.eval (f x)

def complete : (stages : RVStages α β) → stages.Slots → List (Option β)
  | .done, _ => []
  | .stage _ rest, qs => qs.1.map rest.eval :: rest.complete qs.2

def ready : (stages : RVStages α β) → stages.Slots → Bool → Bool
  | .done, _, downstream => downstream
  | .stage _ rest, qs, downstream => qs.1.isNone || rest.ready qs.2 downstream

def output : (stages : RVStages α β) → stages.Slots → Option α → Option β
  | .done, _, input => input
  | .stage _ rest, qs, _ => rest.output qs.2 qs.1

def step : (stages : RVStages α β) → stages.Slots → Option α → Bool → stages.Slots
  | .done, _, _, _ => ()
  | .stage f rest, qs, input, downstream =>
    (if qs.1.isNone || rest.ready qs.2 downstream then input.map f else qs.1,
      rest.step qs.2 qs.1 downstream)

def clear : (stages : RVStages α β) → stages.Slots
  | .done => ()
  | .stage _ rest => (none, rest.clear)

def next (stages : RVStages α β) (qs : stages.Slots) (input : Option α)
    (downstream reset : Bool) : stages.Slots :=
  if reset then stages.clear else stages.step qs input downstream

theorem complete_length (stages : RVStages α β) (qs : stages.Slots) :
    (stages.complete qs).length = stages.depth := by
  induction stages with
  | done => rfl
  | stage f rest ih => exact congrArg (· + 1) (ih qs.2)

theorem complete_ready (stages : RVStages α β) (qs : stages.Slots) (downstream : Bool) :
    rvReady (stages.complete qs) downstream = stages.ready qs downstream := by
  induction stages with
  | done => rfl
  | stage f rest ih =>
    cases hq : qs.1 <;> simp [complete, ready, rvReady, hq, ih]

theorem complete_output (stages : RVStages α β) (qs : stages.Slots) (input : Option α) :
    rvOutput (stages.complete qs) (input.map stages.eval) = stages.output qs input := by
  induction stages with
  | done => cases input <;> rfl
  | stage f rest ih => exact ih qs.2 qs.1

/-- Every typed stage reads the old predecessor. Normalization applies only the
remaining functions and therefore preserves FIFO semantics even for lossy maps. -/
theorem step_refines (stages : RVStages α β) (qs : stages.Slots)
    (input : Option α) (downstream : Bool) :
    stages.complete (stages.step qs input downstream) =
      rvStep (stages.complete qs) (input.map stages.eval) downstream := by
  induction stages with
  | done => rfl
  | stage f rest ih =>
    simp only [step, complete, rvStep, rvReady, ← complete_ready rest, ih]
    have occupied : (qs.1.map rest.eval).isNone = qs.1.isNone := by cases qs.1 <;> rfl
    simp only [occupied]
    congr 1
    split
    · cases input <;> rfl
    · rfl

theorem clear_refines (stages : RVStages α β) :
    stages.complete stages.clear = List.replicate stages.depth none := by
  induction stages with
  | done => rfl
  | stage f rest ih => simp [complete, clear, depth, ih, List.replicate_succ]

theorem next_refines (stages : RVStages α β) (qs : stages.Slots)
    (input : Option α) (downstream reset : Bool) :
    stages.complete (stages.next qs input downstream reset) =
      rvNext (stages.complete qs) (input.map stages.eval) downstream reset := by
  cases reset
  · exact stages.step_refines qs input downstream
  · simp [next, rvNext, clear_refines, List.map_const', complete_length]

theorem conservation (stages : RVStages α β) (qs : stages.Slots)
    (input : Option α) (downstream : Bool) :
    (if downstream then (stages.output qs input).toList else []) ++
        rvContents (stages.complete (stages.step qs input downstream)) =
      rvContents (stages.complete qs) ++
        (if stages.ready qs downstream then (input.map stages.eval).toList else []) := by
  simpa only [step_refines, complete_output, complete_ready] using
    rvStep_conservation (stages.complete qs) (input.map stages.eval) downstream

def accepted (stages : RVStages α β) (qs : stages.Slots)
    (inputs : List (Option α × Bool)) : List β :=
  transferTrace (fun s i => stages.step s i.1 i.2)
    (fun s i => if stages.ready s i.2 then (i.1.map stages.eval).toList else []) qs inputs

def emitted (stages : RVStages α β) (qs : stages.Slots)
    (inputs : List (Option α × Bool)) : List β :=
  transferTrace (fun s i => stages.step s i.1 i.2)
    (fun s i => if i.2 then (stages.output s i.1).toList else []) qs inputs

theorem run_conservation (stages : RVStages α β) (qs : stages.Slots)
    (inputs : List (Option α × Bool)) :
    stages.emitted qs inputs ++
        rvContents (stages.complete (inputs.foldl (fun qs i => stages.step qs i.1 i.2) qs)) =
      rvContents (stages.complete qs) ++ stages.accepted qs inputs := by
  unfold emitted accepted
  apply transferTrace_conservation (contents := fun s => rvContents (stages.complete s))
  exact fun s i => stages.conservation s i.1 i.2

theorem output_stable (stages : RVStages α β) (qs : stages.Slots)
    (input nextInput : Option α) (nonempty : 0 < stages.depth)
    (offered : stages.output qs input = some y) :
    stages.output (stages.step qs input false) nextInput = some y := by
  have preserved := rv_output_stable (stages.complete qs) (input.map stages.eval)
    (nextInput.map stages.eval) y (by simpa only [complete_length] using nonempty)
    ((stages.complete_output _ _).trans offered)
  simpa only [← step_refines, complete_output] using preserved

/-- Both endpoint types and every intermediate type may depend on interacting
parameters. No width conversion is implicit in this delivery theorem. -/
theorem accepted_deadline (stages : RVStages α β) (states : Nat → stages.Slots)
    (input : Nat → Option α) (downstream : Nat → Bool)
    (steps : ∀ t, states (t + 1) = stages.step (states t) (input t) (downstream t))
    (response : ∀ t, start ≤ t → ∀ y, stages.output (states t) (input t) = some y →
      Within t bound (fun u => downstream u = true))
    (nonempty : 0 < stages.depth) (offered : input start = some x)
    (accepted : stages.ready (states start) (downstream start) = true) :
    ∃ t, start < t ∧ t ≤ start + stages.depth * (bound + 1) ∧
      stages.output (states t) (input t) = some (stages.eval x) ∧ downstream t = true := by
  obtain ⟨t, ht, deadline, payload, ready⟩ := rv_accepted_deadline
    (x := stages.eval x)
    (fun t => stages.complete (states t)) (fun t => (input t).map stages.eval) downstream
    (fun t => stages.complete_length (states t))
    (fun t => by rw [steps, step_refines])
    (fun t ht y hy => response t ht y ((stages.complete_output _ _).symm.trans hy))
    nonempty (by simp [offered]) (by simpa only [complete_ready] using accepted)
  exact ⟨t, ht, deadline, (stages.complete_output _ _).symm.trans payload, ready⟩

end RVStages

end Rohd.Spec
