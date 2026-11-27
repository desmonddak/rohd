-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Tactics.lean
-- A tactic and a command for checking generated ROHD Lean models that are
-- written against Lean's elaborator.
--
-- 2026 November 25
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Lean.Elab.Tactic
import Rohd.Prelude

/-!
These are apart from `Rohd.Prelude` because they import Lean's elaborator,
which takes half a second to load. `bv_decide` is built into Lean and needs
no such import, so a file of proofs that uses neither of these starts
faster without them.
-/

namespace Rohd

open Lean Elab Tactic Meta in
/-- Case-split every local variable of type `BitVec 1` into `0#1` and `1#1`.

Used for goals over symbolic widths, which `bv_decide` cannot handle: once
the one-bit control values are fixed, `simp` reduces every multiplexer and
the remaining goal is about opaque payloads. -/
elab "bv1_cases" : tactic => withMainContext do
  let mut names : Array Name := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail || decl.isLet then continue
    let ty ← whnfR (← instantiateMVars decl.type)
    if ty.isAppOfArity ``BitVec 1 then
      if (← isDefEq (ty.getArg! 0) (mkNatLit 1)) then
        names := names.push decl.userName
  for n in names do
    let id := mkIdent n
    evalTactic (← `(tactic|
      all_goals (rcases BitVec.eq_zero_or_eq_one $id with h | h <;> subst h)))

open Lean Elab Command in
/-- Fails unless the named theorem depends on no axioms beyond Lean's three
standard ones, and so is verified by the kernel alone.

A proof closed by `bv_decide`'s SAT solver does not pass: its certificate is
validated by compiled code, which Lean records as an additional axiom. -/
elab "#kernel_checked " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← collectAxioms name).filter (!standard.contains ·)
  unless extra.isEmpty do
    throwError "{name} depends on axioms beyond Lean's standard ones: {extra}"

end Rohd
