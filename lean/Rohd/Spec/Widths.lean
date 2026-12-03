-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Widths.lean
-- Logarithmic capacity and rounded generator-parameter specifications.
--
-- 2026 December 1
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Prelude

namespace Rohd.Spec

def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

def bitLength (n : Nat) : Nat :=
  if n = 0 then 0 else Nat.log2 n + 1

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

def roundUp (n d : Nat) : Nat := ceilDiv n d * d

def roundDown (n d : Nat) : Nat := n / d * d

/-- Index widths are minimal for the range from zero through `n - 1`. -/
theorem ceilLog2_le_iff (hn : 0 < n) :
    ceilLog2 n ≤ k ↔ n ≤ 2 ^ k := by
  by_cases h : n ≤ 1
  · have : n = 1 := by omega
    simp [ceilLog2, this, Nat.one_le_two_pow]
  · have hp : n - 1 ≠ 0 := by omega
    simp only [ceilLog2, ite_eq_right h]
    calc
      Nat.log2 (n - 1) + 1 ≤ k ↔ Nat.log2 (n - 1) < k := by omega
      _ ↔ n - 1 < 2 ^ k := Nat.log2_lt hp
      _ ↔ n ≤ 2 ^ k := by omega

theorem index_capacity (hn : 0 < n) : n ≤ 2 ^ ceilLog2 n :=
  (ceilLog2_le_iff hn).mp (Nat.le_refl _)

/-- A full-capacity count needs one more bit at powers of two. -/
theorem bitLength_le_iff (hn : 0 < n) :
    bitLength n ≤ k ↔ n < 2 ^ k := by
  have hp : n ≠ 0 := by omega
  simp only [bitLength, ite_eq_right hp]
  calc
    Nat.log2 n + 1 ≤ k ↔ Nat.log2 n < k := by omega
    _ ↔ n < 2 ^ k := Nat.log2_lt hp

theorem count_capacity (hn : 0 < n) : n < 2 ^ bitLength n :=
  (bitLength_le_iff hn).mp (Nat.le_refl _)

/-- This characterizes every floor-log region, including its boundaries. -/
theorem floorLog2_region (hn : 0 < n) :
    Nat.log2 n = k ↔ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) :=
  Nat.log2_eq_iff (by omega)

theorem ceilDiv_le_iff (hd : 0 < d) :
    ceilDiv n d ≤ k ↔ n ≤ k * d := by
  rw [ceilDiv, Nat.div_le_iff_le_mul_add_pred hd]
  rw [Nat.mul_comm d k]
  omega

theorem roundUp_bounds (hd : 0 < d) :
    n ≤ roundUp n d ∧ roundUp n d < n + d := by
  have lower := Nat.lt_div_mul_add (a := n + d - 1) hd
  have upper := Nat.div_mul_le_self (n + d - 1) d
  simp only [roundUp, ceilDiv]
  omega

theorem roundDown_bounds (hd : 0 < d) :
    roundDown n d ≤ n ∧ n < roundDown n d + d := by
  exact ⟨Nat.div_mul_le_self n d, Nat.lt_div_mul_add hd⟩

theorem roundUp_multiple : d ∣ roundUp n d := by
  exact ⟨ceilDiv n d, by simp [roundUp, Nat.mul_comm]⟩

/-- Quotient regions have exact inclusive/exclusive boundaries. -/
theorem quotient_region {n d q : Nat} (hd : 0 < d) :
    n / d = q ↔ q * d ≤ n ∧ n < (q + 1) * d := by
  rw [Nat.div_eq_iff hd]
  simp only [Nat.add_mul, Nat.one_mul]
  omega

/-- Every positive-modulus tuple is either aligned or has a bounded residue. -/
theorem residue_partition {n d : Nat} (hd : 0 < d) :
    n % d = 0 ∨ (0 < n % d ∧ n % d < d) := by
  have bound := Nat.mod_lt n hd
  omega

theorem residue_disjoint {n d : Nat} : ¬ (n % d = 0 ∧ 0 < n % d) := by omega

theorem quotient_remainder {n d : Nat} : n / d * d + n % d = n := by
  have h := Nat.mod_add_div' n d
  omega

/-- An exact residue class needs only a quotient witness, not enumeration. -/
theorem remainder_region {n d r : Nat} (hd : 0 < d) :
    n % d = r ↔ ∃ q, n = q * d + r ∧ r < d := by
  constructor
  · intro h
    exact ⟨n / d, by rw [← h]; exact quotient_remainder.symm,
      by rw [← h]; exact Nat.mod_lt n hd⟩
  · rintro ⟨q, hn, hr⟩
    rw [hn, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem congruence_periodic {n q d : Nat} : (n + q * d) % d = n % d := by simp

theorem divisible_iff_zero_residue {n d : Nat} : d ∣ n ↔ n % d = 0 :=
  Nat.dvd_iff_mod_eq_zero

/-- Alignment is exactly the region where rounding does not change size. -/
theorem roundUp_exact_iff (hd : 0 < d) : roundUp n d = n ↔ d ∣ n := by
  constructor
  · intro h
    rw [← h]
    exact roundUp_multiple
  · intro h
    have exactSize := Nat.div_mul_cancel h
    have bound : ceilDiv n d ≤ n / d :=
      (ceilDiv_le_iff hd).mpr (by omega)
    have upper := Nat.mul_le_mul_right d bound
    have lower := (roundUp_bounds (n := n) hd).1
    simp only [roundUp] at lower ⊢
    omega

theorem min_max_sum {a b : Nat} : min a b + max a b = a + b := by omega

theorem min_region {a b : Nat} : min a b = a ↔ a ≤ b := by omega

theorem max_region {a b : Nat} : max a b = a ↔ b ≤ a := by omega

theorem positive_min {a b : Nat} : 0 < min a b ↔ 0 < a ∧ 0 < b := by omega

theorem subtraction_region {w offset : Nat} : 0 < w - offset ↔ offset < w := by omega

theorem bounded_subtraction {w offset : Nat} (h : offset ≤ w) :
    (w - offset) + offset = w := by
  omega

theorem power_positive_region {b e : Nat} : 0 < b ^ e ↔ 0 < b ∨ e = 0 :=
  Nat.pow_pos_iff

end Rohd.Spec
