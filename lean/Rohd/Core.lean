-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Core.lean
-- The definitions that generated ROHD models refer to.
--
-- 2026 November 25
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

/-!
This file imports nothing. Every generated definition imports it, and a
large design is hundreds of them, each elaborated by its own process:
loading the tactic framework that `Rohd.Prelude` needs would take longer
than elaborating most definitions.
-/

namespace Rohd

/-- ROHD's `Power` gate: exponentiation truncated to the operand width. -/
def pow (a b : BitVec w) : BitVec w := BitVec.ofNat w (a.toNat ^ b.toNat)

/-! ### Shifts by a signal

The amount is limited to the width of the value shifted. That gives the same
result, and keeps the model cheap to evaluate when the amount is a wide bus
holding a huge value: shifting a number left by 2^100 places is not a
computation to attempt. The `_eq` lemmas rewrite these to the core
operators, which `bv_decide` understands. -/

def shl (a : BitVec w) (s : BitVec m) : BitVec w := a <<< min s.toNat w
def shr (a : BitVec w) (s : BitVec m) : BitVec w := a >>> min s.toNat w
def sar (a : BitVec w) (s : BitVec m) : BitVec w :=
  a.sshiftRight (min s.toNat w)

end Rohd
