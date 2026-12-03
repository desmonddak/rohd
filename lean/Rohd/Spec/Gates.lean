-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Gates.lean
-- The elementary meaning of every operator the ROHD LeanSynthesizer emits,
-- for all widths.
--
-- 2026 November 24
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Prelude

namespace Rohd.Spec

variable {w m : Nat}

/-- A one-bit result is set exactly when the Boolean it encodes is true. -/
theorem ofBool_eq_one (b : Bool) : BitVec.ofBool b = 1#1 ↔ b = true := by
  cases b <;> decide

/-! ### Bitwise gates: each result bit is the Boolean function of the
corresponding operand bits. -/

theorem not_bit (a : BitVec w) {i : Nat} (h : i < w) :
    (~~~a).getLsbD i = !a.getLsbD i := by
  simp [h]

theorem and_bit (a b : BitVec w) (i : Nat) :
    (a &&& b).getLsbD i = (a.getLsbD i && b.getLsbD i) := by
  simp

theorem or_bit (a b : BitVec w) (i : Nat) :
    (a ||| b).getLsbD i = (a.getLsbD i || b.getLsbD i) := by
  simp

theorem xor_bit (a b : BitVec w) (i : Nat) :
    (a ^^^ b).getLsbD i = (a.getLsbD i ^^ b.getLsbD i) := by
  simp

/-! ### Reductions -/

/-- AND-reduction is set exactly when every bit is set. -/
theorem andReduce_iff (a : BitVec w) :
    BitVec.ofBool (a == BitVec.allOnes w) = 1#1 ↔
      ∀ i, i < w → a.getLsbD i = true := by
  rw [ofBool_eq_one, beq_iff_eq]
  constructor
  · intro h i hi
    simp [h, hi]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [h i hi, hi]

/-- OR-reduction is set exactly when some bit is set. -/
theorem orReduce_iff (a : BitVec w) :
    BitVec.ofBool (a != 0#w) = 1#1 ↔ ∃ i, a.getLsbD i = true := by
  rw [ofBool_eq_one, bne_iff_ne]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnone
    apply h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : ¬ a.getLsbD i = true := fun hb => hnone ⟨i, hb⟩
    simpa using this
  · intro ⟨i, hi⟩ h
    simp [h] at hi

/-- The parity of the bits of a vector: the meaning of XOR-reduction. -/
def parity (a : BitVec w) : Bool :=
  (List.range w).foldl (fun acc i => acc ^^ a.getLsbD i) false

/-! ### Arithmetic: results are the natural-number operation, truncated to
the operand width. -/

theorem add_toNat (a b : BitVec w) :
    (a + b).toNat = (a.toNat + b.toNat) % 2 ^ w := by
  simp [BitVec.toNat_add]

/-- The carry out of an addition is set exactly when the sum does not fit. -/
theorem carry_iff (a b : BitVec w) :
    BitVec.ofBool
        (BitVec.msb (BitVec.setWidth (w + 1) a + BitVec.setWidth (w + 1) b))
      = 1#1 ↔ 2 ^ w ≤ a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have h1 : a.toNat % 2 ^ (w + 1) = a.toNat :=
    Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)
  have h2 : b.toNat % 2 ^ (w + 1) = b.toNat :=
    Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)
  have h3 : (a.toNat + b.toNat) % 2 ^ (w + 1) = a.toNat + b.toNat :=
    Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)
  rw [ofBool_eq_one, BitVec.msb_eq_decide]
  simp [BitVec.toNat_add, h1, h2, h3]

/-- Subtraction is the difference modulo `2 ^ w`. -/
theorem sub_toNat (a b : BitVec w) :
    (a - b).toNat = (a.toNat + (2 ^ w - b.toNat)) % 2 ^ w := by
  rw [BitVec.toNat_sub]
  congr 1
  omega

theorem mul_toNat (a b : BitVec w) :
    (a * b).toNat = a.toNat * b.toNat % 2 ^ w := by
  simp [BitVec.toNat_mul]

/-- Unsigned division. (ROHD reports `X` when dividing by zero; the model
yields zero.) -/
theorem div_toNat (a b : BitVec w) : (a / b).toNat = a.toNat / b.toNat := by
  simp

/-- Unsigned remainder. (ROHD reports `X` for a zero divisor; the model
yields the dividend.) -/
theorem mod_toNat (a b : BitVec w) : (a % b).toNat = a.toNat % b.toNat := by
  simp

theorem pow_toNat (a b : BitVec w) :
    (Rohd.pow a b).toNat = a.toNat ^ b.toNat % 2 ^ w := by
  simp [Rohd.pow]

/-! ### Comparisons are unsigned. -/

theorem eq_iff (a b : BitVec w) : BitVec.ofBool (a == b) = 1#1 ↔ a = b := by
  rw [ofBool_eq_one, beq_iff_eq]

theorem ne_iff (a b : BitVec w) : BitVec.ofBool (a != b) = 1#1 ↔ a ≠ b := by
  rw [ofBool_eq_one, bne_iff_ne]

theorem lt_iff (a b : BitVec w) :
    BitVec.ofBool (BitVec.ult a b) = 1#1 ↔ a.toNat < b.toNat := by
  rw [ofBool_eq_one]
  simp [BitVec.ult]

theorem le_iff (a b : BitVec w) :
    BitVec.ofBool (BitVec.ule a b) = 1#1 ↔ a.toNat ≤ b.toNat := by
  rw [ofBool_eq_one]
  simp [BitVec.ule]

/-! ### Shifts by a signal amount of any width. Shifting by the operand
width or more yields zero (or the sign, for an arithmetic shift). -/

theorem shiftLeft_toNat (a : BitVec w) (s : BitVec m) :
    (Rohd.shl a s).toNat = a.toNat * 2 ^ s.toNat % 2 ^ w := by
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem shiftRight_toNat (a : BitVec w) (s : BitVec m) :
    (Rohd.shr a s).toNat = a.toNat / 2 ^ s.toNat := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- An arithmetic right shift is a right shift of the signed value. -/
theorem arithmeticShiftRight_toInt (a : BitVec w) (s : BitVec m) :
    (Rohd.sar a s).toInt = a.toInt >>> s.toNat := by
  simp [BitVec.sshiftRight']

/-! ### Wiring -/

/-- A slice of `n` bits starting at bit `start`. -/
theorem slice_bit (a : BitVec w) (start n i : Nat) :
    (BitVec.extractLsb' start n a).getLsbD i =
      (decide (i < n) && a.getLsbD (start + i)) := by
  simp

/-- Reversed slices retain symbolic bounds and reverse only the selected bits. -/
theorem reverse_slice_bit (a : BitVec w) (start n i : Nat) :
    (BitVec.extractLsb' start n a).reverse.getLsbD i =
      (decide (i < n) && a.getLsbD (start + (n - 1 - i))) := by
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  by_cases hi : i < n
  · have hindex : n - 1 - i < n := by omega
    simp [hi, hindex]
  · simp [hi]

theorem reverse_slice_involution (a : BitVec w) (start n : Nat) :
    (BitVec.extractLsb' start n a).reverse.reverse =
      BitVec.extractLsb' start n a := BitVec.reverse_reverse_eq

/-- Concatenation places the left operand above the right one. -/
theorem concat_toNat (a : BitVec w) (b : BitVec m) :
    (a ++ b).toNat = a.toNat * 2 ^ m + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_eq,
    Nat.shiftLeft_add_eq_or_of_lt b.isLt]

/-- Replication repeats the operand's bits with period `w`. -/
theorem replicate_bit (a : BitVec w) (n i : Nat) :
    (BitVec.replicate n a).getLsbD i =
      (decide (i < w * n) && a.getLsbD (i % w)) := by
  simp [BitVec.getLsbD_replicate]

end Rohd.Spec
