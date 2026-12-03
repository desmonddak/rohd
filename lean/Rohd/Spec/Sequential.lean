-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Sequential.lean
-- Width-independent counter and enabled-register transition specifications.
--
-- 2026 December 1
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Prelude

namespace Rohd.Spec

def registerNext (q d : BitVec w) (enable reset : BitVec 1)
    (resetValue : BitVec w) : BitVec w :=
  if reset = 1#1 then resetValue else if enable = 1#1 then d else q

theorem register_reset (q d r : BitVec w) (enable : BitVec 1) :
    registerNext q d enable 1#1 r = r := by
  simp [registerNext]

theorem register_hold (q d r : BitVec w) :
    registerNext q d 0#1 0#1 r = q := by
  simp [registerNext]

def counterNext (q : BitVec w) (enable reset : BitVec 1) : BitVec w :=
  registerNext q (q + 1#w) enable reset 0#w

def counterRun (q : BitVec w) (inputs : List (BitVec 1 × BitVec 1)) : BitVec w :=
  inputs.foldl (fun q i => counterNext q i.1 i.2) q

/-- Splitting a run into parts does not change the result. -/
theorem counterRun_append (q : BitVec w) (xs ys : List (BitVec 1 × BitVec 1)) :
    counterRun q (xs ++ ys) = counterRun (counterRun q xs) ys := by
  simp [counterRun, List.foldl_append]

/-- Any number of disabled, non-reset edges preserves the count. -/
theorem counterRun_stalled (q : BitVec w) (n : Nat) :
    counterRun q (List.replicate n (0#1, 0#1)) = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [counterRun, List.replicate_succ, counterNext, registerNext] using ih

/-- A one-step simulation lifts to arbitrary finite runs, including event runs. -/
theorem runState_refines {S R I : Type} (step : S → I → S)
    (reference : R → I → R) (stateMap : S → R)
    (hstep : ∀ s i, stateMap (step s i) = reference (stateMap s) i)
    (s : S) (inputs : List I) :
    stateMap (inputs.foldl step s) = inputs.foldl reference (stateMap s) := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simpa only [List.foldl_cons, hstep] using ih (step s i)

/-- State is unchanged across an interval containing only holding events. -/
theorem state_hold_between {S : Type} (states : Nat → S) (lo hi : Nat)
    (ordered : lo ≤ hi)
    (hold : ∀ t, lo ≤ t → t < hi → states (t + 1) = states t) :
    states hi = states lo := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ordered
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show lo + (n + 1) = (lo + n) + 1 by omega, hold (lo + n) (by omega) (by omega)]
    exact ih (by omega) (fun t ht hlt => hold t ht (by omega))

/-- Project an event history onto all sampling edges. Skipping an active edge
is explicitly forbidden; arbitrary intervening holding events are harmless. -/
theorem sampled_steps {S I : Type} (states : Nat → S) (inputs : Nat → I)
    (edge : Nat → Prop) (sample : Nat → Nat) (step : S → I → S)
    (increasing : ∀ n, sample n < sample (n + 1))
    (active : ∀ n, edge (sample n))
    (complete : ∀ n t, sample n < t → t < sample (n + 1) → ¬edge t)
    (advance : ∀ t, edge t → states (t + 1) = step (states t) (inputs t))
    (hold : ∀ t, ¬edge t → states (t + 1) = states t) :
    ∀ n, states (sample (n + 1)) = step (states (sample n)) (inputs (sample n)) := by
  intro n
  have held := state_hold_between states (sample n + 1) (sample (n + 1))
    (by have := increasing n; omega)
    (fun t ht hlt => hold t (complete n t (by omega) hlt))
  exact held.trans (advance (sample n) (active n))

/-- Every stage receives the preceding stage's old value. -/
def pipelineShift {α : Type} : List α → α → List α
  | [], _ => []
  | q :: rest, data => data :: pipelineShift rest q

theorem pipelineShift_length {α : Type} (qs : List α) (data : α) :
    (pipelineShift qs data).length = qs.length := by
  induction qs generalizing data with
  | nil => rfl
  | cons q rest ih => simp [pipelineShift, ih]

def pipelineNext (qs : List (BitVec w)) (data : BitVec w)
    (enable reset : BitVec 1) : List (BitVec w) :=
  if reset = 1#1 then qs.map (fun _ => 0#w)
  else if enable = 1#1 then pipelineShift qs data else qs

theorem pipeline_reset (qs : List (BitVec w)) (data : BitVec w)
    (enable : BitVec 1) :
    pipelineNext qs data enable 1#1 = List.replicate qs.length 0#w := by
  induction qs with
  | nil => simp [pipelineNext]
  | cons q qs ih =>
    simpa [pipelineNext, List.replicate_succ] using congrArg (List.cons 0#w) ih

theorem pipeline_hold (qs : List (BitVec w)) (data : BitVec w) :
    pipelineNext qs data 0#1 0#1 = qs := by simp [pipelineNext]

theorem pipelineNext_length (qs : List (BitVec w)) (data : BitVec w)
    (enable reset : BitVec 1) :
    (pipelineNext qs data enable reset).length = qs.length := by
  simp only [pipelineNext]
  split
  · simp
  · split
    · exact pipelineShift_length qs data
    · rfl

/-- A stage's cycle-zero value is its initial contents. -/
def delaySignal {α : Type} (initial : α) (input : Nat → α) : Nat → α
  | 0 => initial
  | t + 1 => input t

/-- Serial composition of any number of unit-delay contracts. -/
def pipelineSignal {α : Type} (initial : List α) (input : Nat → α) : Nat → α :=
  initial.foldl (fun signal q => delaySignal q signal) input

theorem pipelineSignal_cons {α : Type} (q : α) (qs : List α) (input : Nat → α) :
    pipelineSignal (q :: qs) input = pipelineSignal qs (delaySignal q input) := rfl

/-- Symbolic depth and arbitrary data: no bounded unrolling or depth sweep. -/
theorem pipeline_latency {α : Type} (initial : List α) (input : Nat → α)
    (t : Nat) : pipelineSignal initial input (t + initial.length) = input t := by
  induction initial generalizing input t with
  | nil => rfl
  | cons q qs ih =>
    rw [pipelineSignal_cons, List.length_cons]
    rw [show t + (qs.length + 1) = (t + 1) + qs.length by omega, ih]
    rfl

/-- State shifting and composition of stage contracts describe the same cycle. -/
theorem pipelineSignal_shift {α : Type} (qs : List α) (input : Nat → α)
    (t : Nat) :
    pipelineSignal (pipelineShift qs (input 0)) (fun k => input (k + 1)) t =
      pipelineSignal qs input (t + 1) := by
  induction qs generalizing input with
  | nil => rfl
  | cons q rest ih =>
    simp only [pipelineShift, pipelineSignal_cons]
    have hsignal :
        delaySignal (input 0) (fun k => input (k + 1)) = input := by
      funext k
      cases k <;> rfl
    rw [hsignal]
    exact ih (delaySignal q input)

def pipelineAdvance {α : Type} : List α → (Nat → α) → Nat → List α
  | qs, _, 0 => qs
  | qs, input, t + 1 =>
    pipelineAdvance (pipelineShift qs (input 0)) (fun k => input (k + 1)) t

theorem pipelineSignal_zero {α : Type} (qs : List α) (input : Nat → α) :
    pipelineSignal qs input 0 = qs.getLastD (input 0) := by
  induction qs generalizing input with
  | nil => rfl
  | cons q rest ih =>
    rw [pipelineSignal_cons, ih]
    cases rest <;> rfl

/-- Structural state execution agrees with serial composition of stage contracts. -/
theorem pipelineAdvance_output {α : Type} (qs : List α) (input : Nat → α)
    (t : Nat) :
    (pipelineAdvance qs input t).getLastD (input t) =
      pipelineSignal qs input t := by
  induction t generalizing qs input with
  | zero => exact (pipelineSignal_zero qs input).symm
  | succ t ih =>
    rw [pipelineAdvance, ih]
    exact pipelineSignal_shift qs input t

theorem pipelineAdvance_succ {α : Type} (qs : List α) (input : Nat → α)
    (t : Nat) :
    pipelineAdvance qs input (t + 1) =
      pipelineShift (pipelineAdvance qs input t) (input t) := by
  induction t generalizing qs input with
  | zero => rfl
  | succ t ih =>
    simpa only [pipelineAdvance] using
      ih (pipelineShift qs (input 0)) (fun k => input (k + 1))

theorem pipelineAdvance_fold {α : Type} (qs : List α) (input : Nat → α)
    (t : Nat) :
    pipelineAdvance qs input t =
      (List.range t).foldl (fun qs k => pipelineShift qs (input k)) qs := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [pipelineAdvance_succ, ih, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil]

theorem pipelineAdvance_latency {α : Type} (qs : List α) (input : Nat → α)
    (t : Nat) :
    (pipelineAdvance qs input (t + qs.length)).getLastD (input (t + qs.length)) =
      input t := by
  rw [pipelineAdvance_output, pipeline_latency]

/-- State-machine execution with controls; latency counts enabled, non-reset edges. -/
def pipelineRun (qs : List (BitVec w))
    (inputs : List (BitVec w × BitVec 1 × BitVec 1)) : List (BitVec w) :=
  inputs.foldl (fun qs i => pipelineNext qs i.1 i.2.1 i.2.2) qs

theorem pipelineRun_length (qs : List (BitVec w))
    (inputs : List (BitVec w × BitVec 1 × BitVec 1)) :
    (pipelineRun qs inputs).length = qs.length := by
  induction inputs generalizing qs with
  | nil => rfl
  | cons i rest ih =>
    simpa only [pipelineRun, List.foldl_cons, pipelineNext_length] using
      ih (pipelineNext qs i.1 i.2.1 i.2.2)

/-- Arbitrary stage computations, evaluated from the preceding stage's old value. -/
def pipelineComputeShift {α : Type} : List α → α → (Nat → α → α) → List α
  | [], _, _ => []
  | q :: rest, data, fs =>
    fs 0 data :: pipelineComputeShift rest q (fun i => fs (i + 1))

/-- Independent stalls and reset values; the state list determines the topology. -/
def pipelineComputeNext {α : Type} : List α → α → (Nat → α → α) →
    (Nat → Bool) → Bool → (Nat → α) → List α
  | [], _, _, _, _, _ => []
  | q :: rest, data, fs, stalls, reset, values =>
    (if reset then values 0 else if stalls 0 then q else fs 0 data) ::
      pipelineComputeNext rest q (fun i => fs (i + 1))
        (fun i => stalls (i + 1)) reset (fun i => values (i + 1))

theorem pipelineComputeNext_length {α : Type} (qs : List α) (data : α)
    (fs : Nat → α → α) (stalls : Nat → Bool) (reset : Bool) (values : Nat → α) :
    (pipelineComputeNext qs data fs stalls reset values).length = qs.length := by
  induction qs generalizing data fs stalls values with
  | nil => rfl
  | cons q rest ih => simp only [pipelineComputeNext, List.length_cons, ih]

/-- In particular, a stalled predecessor is read before this cycle's update. -/
theorem pipelineComputeNext_stage {α : Type} (qs : List α) (data : α)
    (fs : Nat → α → α) (stalls : Nat → Bool) (reset : Bool) (values : Nat → α)
    (i : Nat) (hi : i < qs.length) :
    (pipelineComputeNext qs data fs stalls reset values)[i]'(by
      simpa only [pipelineComputeNext_length] using hi) =
      if reset then values i else if stalls i then qs[i]
      else fs i ((data :: qs)[i]'(by simp only [List.length_cons]; omega)) := by
  induction qs generalizing data fs stalls values i with
  | nil => simp at hi
  | cons q rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [pipelineComputeNext, List.getElem_cons_succ] using
        ih q (fun i => fs (i + 1)) (fun i => stalls (i + 1))
          (fun i => values (i + 1)) i (by simpa using hi)

theorem pipelineComputeNext_hold {α : Type} (qs : List α) (data : α)
    (fs : Nat → α → α) (values : Nat → α) :
    pipelineComputeNext qs data fs (fun _ => true) false values = qs := by
  induction qs generalizing data fs values with
  | nil => rfl
  | cons q rest ih => simp [pipelineComputeNext, ih]

theorem pipelineComputeNext_flow {α : Type} (qs : List α) (data : α)
    (fs : Nat → α → α) (values : Nat → α) :
    pipelineComputeNext qs data fs (fun _ => false) false values =
      pipelineComputeShift qs data fs := by
  induction qs generalizing data fs values with
  | nil => rfl
  | cons q rest ih => simp [pipelineComputeNext, pipelineComputeShift, ih]

def pipelineCompose {α : Type} (fs : Nat → α → α) : Nat → α → α
  | 0, data => data
  | n + 1, data => pipelineCompose (fun i => fs (i + 1)) n (fs 0 data)

def pipelineComputeSignal {α : Type} : List α → (Nat → α → α) →
    (Nat → α) → Nat → α
  | [], _, input => input
  | q :: rest, fs, input =>
    pipelineComputeSignal rest (fun i => fs (i + 1))
      (delaySignal q (fun t => fs 0 (input t)))

/-- Fixed latency requires uninterrupted flow, not arbitrary independent stalls. -/
theorem pipelineComputeSignal_latency {α : Type} (qs : List α)
    (fs : Nat → α → α) (input : Nat → α) (t : Nat) :
    pipelineComputeSignal qs fs input (t + qs.length) =
      pipelineCompose fs qs.length (input t) := by
  induction qs generalizing fs input t with
  | nil => rfl
  | cons q rest ih =>
    rw [pipelineComputeSignal, List.length_cons]
    rw [show t + (rest.length + 1) = (t + 1) + rest.length by omega, ih]
    rfl

theorem pipelineComputeSignal_zero {α : Type} (qs : List α)
    (fs : Nat → α → α) (input : Nat → α) :
    pipelineComputeSignal qs fs input 0 = qs.getLastD (input 0) := by
  induction qs generalizing fs input with
  | nil => rfl
  | cons q rest ih =>
    rw [pipelineComputeSignal, ih]
    cases rest <;> rfl

theorem pipelineComputeSignal_shift {α : Type} (qs : List α)
    (fs : Nat → α → α) (input : Nat → α) (t : Nat) :
    pipelineComputeSignal (pipelineComputeShift qs (input 0) fs) fs
        (fun k => input (k + 1)) t =
      pipelineComputeSignal qs fs input (t + 1) := by
  induction qs generalizing fs input with
  | nil => rfl
  | cons q rest ih =>
    simp only [pipelineComputeShift, pipelineComputeSignal]
    have hsignal :
        delaySignal (fs 0 (input 0)) (fun k => fs 0 (input (k + 1))) =
          fun k => fs 0 (input k) := by
      funext k
      cases k <;> rfl
    rw [hsignal]
    exact ih (fun i => fs (i + 1)) (delaySignal q (fun k => fs 0 (input k)))

def pipelineComputeAdvance {α : Type} : List α → (Nat → α → α) →
    (Nat → α) → Nat → List α
  | qs, _, _, 0 => qs
  | qs, fs, input, t + 1 =>
    pipelineComputeAdvance (pipelineComputeShift qs (input 0) fs) fs
      (fun k => input (k + 1)) t

theorem pipelineComputeAdvance_output {α : Type} (qs : List α)
    (fs : Nat → α → α) (input : Nat → α) (t : Nat) :
    (pipelineComputeAdvance qs fs input t).getLastD (input t) =
      pipelineComputeSignal qs fs input t := by
  induction t generalizing qs input with
  | zero => exact (pipelineComputeSignal_zero qs fs input).symm
  | succ t ih =>
    rw [pipelineComputeAdvance, ih]
    exact pipelineComputeSignal_shift qs fs input t

theorem pipelineComputeAdvance_fold {α : Type} (qs : List α)
    (fs : Nat → α → α) (input : Nat → α) (t : Nat) :
    pipelineComputeAdvance qs fs input t =
      (List.range t).foldl (fun qs k => pipelineComputeShift qs (input k) fs) qs := by
  induction t generalizing qs input with
  | zero => rfl
  | succ t ih =>
    rw [pipelineComputeAdvance, ih, List.range_succ_eq_map]
    simp only [List.foldl_cons, List.foldl_map]

theorem pipelineComputeAdvance_latency {α : Type} (qs : List α)
    (fs : Nat → α → α) (input : Nat → α) (t : Nat) :
    (pipelineComputeAdvance qs fs input (t + qs.length)).getLastD
        (input (t + qs.length)) = pipelineCompose fs qs.length (input t) := by
  rw [pipelineComputeAdvance_output, pipelineComputeSignal_latency]

/-- Each stage has its own rising edge and enable. Reset assertion is shared,
asynchronous, and takes priority; every capture reads predecessor old state. -/
def pipelineEventNext {α : Type} : List α → α → (Nat → α → α) →
    (Nat → Bool) → (Nat → Bool) → (Nat → Bool) → Bool → Bool → (Nat → α) → List α
  | [], _, _, _, _, _, _, _, _ => []
  | q :: rest, data, fs, clocks, previous, enables, reset, previousReset, values =>
    (if reset then
      if (!previous 0 && clocks 0) || (!previousReset && reset) then values 0 else q
    else if !previous 0 && clocks 0 && enables 0 then fs 0 data else q) ::
      pipelineEventNext rest q (fun i => fs (i + 1)) (fun i => clocks (i + 1))
        (fun i => previous (i + 1)) (fun i => enables (i + 1))
        reset previousReset (fun i => values (i + 1))

theorem pipelineEventNext_length {α : Type} (qs : List α) (data : α)
    (fs : Nat → α → α) (clocks previous enables : Nat → Bool)
    (reset previousReset : Bool) (values : Nat → α) :
    (pipelineEventNext qs data fs clocks previous enables reset previousReset values).length = qs.length := by
  induction qs generalizing data fs clocks previous enables values with
  | nil => rfl
  | cons q rest ih => simp only [pipelineEventNext, List.length_cons, ih]

theorem pipelineEventNext_stage {α : Type} (qs : List α) (data : α)
    (fs : Nat → α → α) (clocks previous enables : Nat → Bool)
    (reset previousReset : Bool) (values : Nat → α) (i : Nat) (hi : i < qs.length) :
    (pipelineEventNext qs data fs clocks previous enables reset previousReset values)[i]'(by
      simpa only [pipelineEventNext_length] using hi) =
      if reset then
        if (!previous i && clocks i) || (!previousReset && reset) then values i else qs[i]
      else if !previous i && clocks i && enables i then
        fs i ((data :: qs)[i]'(by simp only [List.length_cons]; omega)) else qs[i] := by
  induction qs generalizing data fs clocks previous enables values i with
  | nil => simp at hi
  | cons q rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [pipelineEventNext, List.getElem_cons_succ] using
        ih q (fun i => fs (i + 1)) (fun i => clocks (i + 1))
          (fun i => previous (i + 1)) (fun i => enables (i + 1))
          (fun i => values (i + 1)) i (by simpa using hi)

theorem pipelineEventNext_assert {α : Type} (qs : List α) (data : α)
    (fs : Nat → α → α) (clocks previous enables : Nat → Bool) (values : Nat → α) :
    pipelineEventNext qs data fs clocks previous enables true false values =
      pipelineComputeNext qs data fs (fun _ => true) true values := by
  induction qs generalizing data fs clocks previous enables values with
  | nil => rfl
  | cons q rest ih => simp [pipelineEventNext, pipelineComputeNext, ih]

theorem pipelineCompose_succ {α : Type} (fs : Nat → α → α) (n : Nat) (x : α) :
    pipelineCompose fs (n + 1) x = fs n (pipelineCompose fs n x) := by
  induction n generalizing fs x with
  | zero => rfl
  | succ n ih => simpa only [pipelineCompose] using ih (fun i => fs (i + 1)) (fs 0 x)

/-- A finite stable interval suffices to retain a captured value through its
endpoint; no assumption is made about input values after that endpoint. -/
theorem register_event_capture_until {α : Type} (states input : Nat → α)
    (capture : Nat → Bool) (f : α → α) (edge finish : Nat) (x : α)
    (steps : ∀ t, states (t + 1) = if capture t then f (input t) else states t)
    (active : capture edge = true) (ordered : edge < finish)
    (stable : ∀ t, edge ≤ t → t < finish → input t = x) :
    states finish = f x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show edge + 1 ≤ finish by omega)
  induction n with
  | zero => simp [steps, active, stable edge (by omega) (by omega)]
  | succ n ih =>
    rw [show edge + 1 + (n + 1) = (edge + 1 + n) + 1 by omega, steps]
    rw [stable (edge + 1 + n) (by omega) (by omega)]
    have held := ih (by omega) (fun t ht hlt => stable t ht (by omega))
    simp [held]

/-- Once a stable source is captured, later captures and holds preserve it. -/
theorem register_event_settles {α : Type} (states input : Nat → α)
    (capture : Nat → Bool) (f : α → α) (start edge : Nat) (x : α)
    (steps : ∀ t, states (t + 1) = if capture t then f (input t) else states t)
    (stable : ∀ t, start ≤ t → input t = x)
    (ordered : start ≤ edge) (active : capture edge = true) :
    ∀ t, edge + 1 ≤ t → states t = f x := by
  intro t ht
  exact register_event_capture_until states input capture f edge t x steps active
    (by omega) (fun u hu _ => stable u (by omega))

/-- Two clocked captures need stability only during their finite crossing
window. Clock bounds include the event where each response occurs. -/
theorem two_stage_clock_within {α : Type} (first second input : Nat → α)
    (capture : Nat → Bool) (start bound : Nat) (x : α)
    (firstStep : ∀ t, first (t + 1) = if capture t then input t else first t)
    (secondStep : ∀ t, second (t + 1) = if capture t then first t else second t)
    (stable : ∀ t, start ≤ t → t < start + 2 * (bound + 1) → input t = x)
    (clock : ∀ t, start ≤ t → ∃ u, t ≤ u ∧ u ≤ t + bound ∧ capture u = true) :
    ∃ t, start < t ∧ t ≤ start + 2 * (bound + 1) ∧ second t = x := by
  obtain ⟨a, ha, ab, activeA⟩ := clock start (Nat.le_refl _)
  obtain ⟨b, hab, bb, activeB⟩ := clock (a + 1) (by omega)
  have firstValue := register_event_capture_until first input capture id a b x
    firstStep activeA (by omega)
    (fun t ht hlt => stable t (by omega) (by omega))
  exact ⟨b + 1, by omega, by omega, by simp [secondStep, activeB, firstValue]⟩

def pipelineEventDelay (bounds : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => pipelineEventDelay bounds n + bounds n + 1

theorem pipelineEventDelay_uniform (bound depth : Nat) :
    pipelineEventDelay (fun _ => bound) depth = depth * (bound + 1) := by
  induction depth with
  | zero => simp [pipelineEventDelay]
  | succ depth ih => simp [pipelineEventDelay, ih, Nat.add_mul]; omega

/-- Independent enabled clocks compose under a stable input and bounded
capture response. This is settling of a held value, not a FIFO/CDC theorem. -/
theorem pipeline_independent_settles {α : Type} (signals : Nat → Nat → α)
    (capture : Nat → Nat → Bool) (fs : Nat → α → α) (bounds : Nat → Nat)
    (depth start : Nat) (x : α)
    (steps : ∀ i, i < depth → ∀ t,
      signals (i + 1) (t + 1) =
        if capture i t then fs i (signals i t) else signals (i + 1) t)
    (stable : ∀ t, start ≤ t → signals 0 t = x)
    (response : ∀ i, i < depth → ∀ t, start ≤ t →
      ∃ u, t ≤ u ∧ u ≤ t + bounds i ∧ capture i u = true) :
    ∃ t, start ≤ t ∧ t ≤ start + pipelineEventDelay bounds depth ∧
      ∀ u, t ≤ u → signals depth u = pipelineCompose fs depth x := by
  have composed (n : Nat) (hn : n ≤ depth) :
      ∃ t, start ≤ t ∧ t ≤ start + pipelineEventDelay bounds n ∧
        ∀ u, t ≤ u → signals n u = pipelineCompose fs n x := by
    induction n with
    | zero => exact ⟨start, by omega, by simp [pipelineEventDelay], stable⟩
    | succ n ih =>
      obtain ⟨t, ht, deadline, settled⟩ := ih (by omega)
      obtain ⟨edge, hte, edgeBound, active⟩ := response n (by omega) t ht
      refine ⟨edge + 1, by omega, ?_, ?_⟩
      · simp only [pipelineEventDelay]; omega
      · intro u hu
        rw [pipelineCompose_succ]
        exact register_event_settles (signals (n + 1)) (signals n) (capture n)
          (fs n) t edge _ (steps n (by omega)) settled hte active u hu
  exact composed depth (Nat.le_refl _)

end Rohd.Spec
