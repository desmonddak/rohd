-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Prelude.lean
-- Lemmas and co-simulation helpers for checking generated ROHD Lean models.
--
-- 2026 November 24
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Std.Tactic.BVDecide
import Rohd.Core

namespace Rohd

/-! The limited shifts of `Rohd.Core` are the core operators, which
`bv_decide` understands. -/

@[simp] theorem shl_eq (a : BitVec w) (s : BitVec m) : shl a s = a <<< s := by
  ext i hi
  by_cases h : s.toNat ≤ w
  · simp [shl, Nat.min_eq_left h]
  · have hw : min s.toNat w = w := Nat.min_eq_right (by omega)
    simp [shl, hw]
    omega

@[simp] theorem shr_eq (a : BitVec w) (s : BitVec m) : shr a s = a >>> s := by
  ext i hi
  by_cases h : s.toNat ≤ w
  · simp [shr, Nat.min_eq_left h]
  · have hw : min s.toNat w = w := Nat.min_eq_right (by omega)
    simp [shr, hw]
    exact BitVec.getLsbD_of_ge _ _ (by omega)

@[simp] theorem sar_eq (a : BitVec w) (s : BitVec m) :
    sar a s = BitVec.sshiftRight' a s := by
  ext i hi
  by_cases h : s.toNat ≤ w
  · simp [sar, Nat.min_eq_left h, BitVec.sshiftRight_eq']
  · have hw : min s.toNat w = w := Nat.min_eq_right (by omega)
    have h1 : ¬ (s.toNat + i < w) := by omega
    simp [sar, hw, BitVec.sshiftRight_eq', BitVec.getElem_sshiftRight, h1]
    omega

/-- A property preserved by every step holds after any input sequence.

Generated transition systems define `runState s inputs` as
`inputs.foldl stepIn s`, so this lifts a one-step proof (which `bv_decide`
can usually discharge) to every reachable state. -/
theorem runState_invariant {σ ι : Type} (step : σ → ι → σ) (P : σ → Prop)
    (hstep : ∀ s i, P s → P (step s i)) :
    ∀ (inputs : List ι) (s : σ), P s → P (inputs.foldl step s) := by
  intro inputs
  induction inputs with
  | nil => intro s h; exact h
  | cons i rest ih => intro s h; exact ih (step s i) (hstep s i h)

/-- Reads a table of values recorded from a simulation: one row per line,
each `width` decimal numbers separated by spaces, of which the first
`inputs` are returned apart from the rest. An `x` among the rest marks a
value the simulation left unknown.

Returns `none` unless the text is exactly `rows` well-formed rows, so that
a check over the table cannot pass on a truncated or malformed one. Tables
are text because Lean elaborates a literal of thousands of structures far
more slowly than it parses and evaluates this. -/
def table? (rows inputs width : Nat) (text : String) :
    Option (List (Array Nat × Array (Option Nat))) := do
  let lines := (text.splitOn "\n").filter (· ≠ "")
  guard (lines.length = rows)
  lines.mapM fun line => do
    let values := ((line.splitOn " ").filter (· ≠ "")).toArray
    guard (values.size = width)
    let known ← (values.extract 0 inputs).mapM String.toNat?
    let rest ← (values.extract inputs width).mapM fun value =>
      if value = "x" then some none else value.toNat?.map some
    pure (known, rest)

#guard table? 2 1 3 "1 2 x\n4 5 6"
  == some [(#[1], #[some 2, none]), (#[4], #[some 5, some 6])]
-- A missing row, a missing or extra value, an unknown input, and anything
-- that is not a number are all refused.
#guard (table? 2 1 3 "1 2 x").isNone
#guard (table? 1 1 3 "1 2").isNone
#guard (table? 1 1 3 "1 2 3 4").isNone
#guard (table? 1 1 3 "x 2 3").isNone
#guard (table? 1 1 3 "1 2 y").isNone

/-- Whether `actual` is the recorded value `expected`, when that is known. -/
def agrees (expected : Option Nat) (actual : BitVec w) : Bool :=
  expected.all (· == actual.toNat)

end Rohd
