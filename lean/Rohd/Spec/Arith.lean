-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Arith.lean
-- Specifications of integer arithmetic on bit-vectors.
--
-- 2026 November 24
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Prelude

namespace Rohd.Spec

/-- Unsigned addition producing the full `w+1`-bit result (carry in the MSB). -/
def addWide (a b : BitVec w) : BitVec (w + 1) :=
  a.setWidth (w + 1) + b.setWidth (w + 1)

/-- Unsigned addition with a one-bit carry-in, producing `w+1` bits. -/
def addWideCarry (a b : BitVec w) (cin : BitVec 1) : BitVec (w + 1) :=
  a.setWidth (w + 1) + b.setWidth (w + 1) + cin.setWidth (w + 1)

theorem addWideCarry_zero (a b : BitVec w) :
    addWideCarry a b 0#1 = addWide a b := by
  simp [addWideCarry, addWide]

/-- The two's complement value, in `k` bits, of the magnitude `m` negated
when the sign bit `s` is set. -/
def signedValue (s : BitVec 1) (m : BitVec w) (k : Nat) : BitVec k :=
  bif s == 1#1 then -m.setWidth k else m.setWidth k

/-- Every bit at or above the lowest set bit of `x`. -/
def orScan (x : BitVec w) : BitVec w := x ||| -x

/-- The lowest set bit of `x` alone, or zero. -/
def lowestSet (x : BitVec w) : BitVec w := x &&& -x

/-- The magnitude of the two's complement `x`, in the `w+1` bits that also
hold the magnitude of the most negative value. -/
def magnitudeWide (x : BitVec w) : BitVec (w + 1) :=
  bif x.msb then -x.signExtend (w + 1) else x.signExtend (w + 1)

/-- Whether `log` is the least number of bits that count `x` values: zero
for `x ≤ 1`, and otherwise `2 ^ (log - 1) < x ≤ 2 ^ log`. -/
def isLog2Ceil (x : BitVec w) (log : BitVec k) : Bool :=
  let wide := x.setWidth (w + 1)
  bif x.ule 1#w then log == 0#k
  else (1#(w + 1) <<< (log - 1)).ult wide && wide.ule (1#(w + 1) <<< log)

/-- Whether `q` is `x / y` rounded up, for a nonzero `y`: the least `q`
with `x ≤ q * y`. -/
def isCeilDivide (x y q : BitVec w) : Bool :=
  let product := q.setWidth (2 * w) * y.setWidth (2 * w)
  (x.setWidth (2 * w)).ule product
    && product.ult (x.setWidth (2 * w) + y.setWidth (2 * w))

end Rohd.Spec
