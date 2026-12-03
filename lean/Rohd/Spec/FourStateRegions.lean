-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- FourStateRegions.lean
-- Symbolic four-state definedness and exceptional value/width regions.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.FourState
import Rohd.Spec.Sequential

namespace Rohd.Spec

variable {w m : Nat}

/-- A positive-width guarded result is defined exactly when its guard holds.
The empty vector is deliberately excluded: it has no unknown bits. -/
theorem guard_defined_iff (hw : 0 < w) (k : Bool) (r : BitVec w) :
    (LV.guard k r).known = true ↔ k = true := by
  have hx : (LV.allX w).known = false := by
    simp only [LV.known, LV.allX, beq_eq_false_iff_ne]
    intro h
    have hb := congrArg (fun x : BitVec w => x.getLsbD 0) h
    simp [hw] at hb
  cases k <;> simp [hx]

/-- Division/remainder's normal value region, not a generator-width condition. -/
def DivDefined (a b : LV w) : Prop :=
  a.known = true ∧ b.known = true ∧ b.val ≠ 0#w

/-- The known zero-divisor region; unknown operands belong to `DivUnknown`. -/
def DivZero (a b : LV w) : Prop :=
  a.known = true ∧ b.known = true ∧ b.val = 0#w

def DivUnknown (a b : LV w) : Prop := a.known = false ∨ b.known = false

theorem div_regions_cover (a b : LV w) :
    DivDefined a b ∨ DivZero a b ∨ DivUnknown a b := by
  cases ha : a.known <;> cases hb : b.known <;>
    by_cases hz : b.val = 0#w <;>
    simp [DivDefined, DivZero, DivUnknown, ha, hb, hz]

theorem div_regions_disjoint (a b : LV w) :
    ¬ (DivDefined a b ∧ DivZero a b) ∧
    ¬ (DivDefined a b ∧ DivUnknown a b) ∧
    ¬ (DivZero a b ∧ DivUnknown a b) := by
  simp only [DivDefined, DivZero, DivUnknown]
  cases a.known <;> cases b.known <;> simp

def lvDiv (a b : LV w) : LV w :=
  LV.guard (a.known && b.known && (b.val != 0#w)) (a.val / b.val)

def lvMod (a b : LV w) : LV w :=
  LV.guard (a.known && b.known && (b.val != 0#w)) (a.val % b.val)

theorem div_defined_iff (hw : 0 < w) (a b : LV w) :
    (lvDiv a b).known = true ↔ DivDefined a b := by
  simp [lvDiv, guard_defined_iff hw, DivDefined, and_assoc]

theorem mod_defined_iff (hw : 0 < w) (a b : LV w) :
    (lvMod a b).known = true ↔ DivDefined a b := by
  simp [lvMod, guard_defined_iff hw, DivDefined, and_assoc]

theorem div_normal (a b : LV w) (h : DivDefined a b) :
    lvDiv a b = LV.ofBV (a.val / b.val) ∧
    lvMod a b = LV.ofBV (a.val % b.val) := by
  rcases h with ⟨ha, hb, hz⟩
  simp [lvDiv, lvMod, ha, hb, bne_iff_ne.mpr hz]

/-- Exceptional arithmetic produces X, not zero or an arbitrary known value. -/
theorem div_exceptional (a b : LV w) (h : DivZero a b ∨ DivUnknown a b) :
    lvDiv a b = LV.allX w ∧ lvMod a b = LV.allX w := by
  rcases h with ⟨ha, hb, hz⟩ | (ha | hb)
  · simp [lvDiv, lvMod, hz]
  · simp [lvDiv, lvMod, ha]
  · simp [lvDiv, lvMod, hb]

/-- Only the selected payload bit must be known, not the entire payload. -/
def IndexDefined (a : LV w) (i : LV m) : Prop :=
  i.known = true ∧ i.val.toNat < w ∧ a.inv.getLsbD i.val.toNat = false

theorem index_defined_iff (a : LV w) (i : LV m) :
    (LV.index a i).known = true ↔ IndexDefined a i := by
  cases hk : i.known <;> by_cases hb : i.val.toNat < w <;>
    simp [LV.index, IndexDefined, hk, hb] <;>
    cases hs : a.inv.getLsbD i.val.toNat <;>
    simp_all [LV.known, LV.allX]

/-- An unknown or out-of-range index yields X even for a known-zero payload. -/
theorem index_exceptional (a : LV w) (i : LV m)
    (h : i.known = false ∨ w ≤ i.val.toNat) :
    LV.index a i = LV.allX 1 := by
  rcases h with hk | hb
  · simp [LV.index, hk]
  · simp [LV.index, show ¬ i.val.toNat < w by omega]

/-- In-range indexing preserves both rails, including a selected Z. -/
theorem index_in_range (a : LV w) (i : LV m)
    (hk : i.known = true) (hb : i.val.toNat < w) :
    LV.index a i =
      ⟨BitVec.ofBool (a.val.getLsbD i.val.toNat),
       BitVec.ofBool (a.inv.getLsbD i.val.toNat)⟩ := by
  simp [LV.index, hk, hb]

/-- The four index regions are exhaustive: unknown index, out of range,
selected known bit, or selected unknown bit (which may be X or Z). -/
theorem index_regions_cover (a : LV w) (i : LV m) :
    i.known = false ∨
    (i.known = true ∧ w ≤ i.val.toNat) ∨
    IndexDefined a i ∨
    (i.known = true ∧ i.val.toNat < w ∧ a.inv.getLsbD i.val.toNat = true) := by
  by_cases hk : i.known = true
  · by_cases hb : i.val.toNat < w
    · cases hs : a.inv.getLsbD i.val.toNat <;>
        first
        | exact .inr (.inr (.inl ⟨hk, hb, hs⟩))
        | exact .inr (.inr (.inr ⟨hk, hb, rfl⟩))
    · exact .inr (.inl ⟨hk, Nat.le_of_not_gt hb⟩)
  · exact .inl (Bool.eq_false_iff.mpr hk)

/-- Exact parameter region where every representable index is in range.
This quantifies over both widths, with no width or value sweep. -/
theorem all_indices_in_range_iff :
    (∀ i : BitVec m, i.toNat < w) ↔ 2 ^ m ≤ w := by
  constructor
  · intro h
    have hm := h (BitVec.allOnes m)
    simp only [BitVec.toNat_allOnes] at hm
    have hp : 0 < 2 ^ m := Nat.two_pow_pos m
    omega
  · intro h i
    exact Nat.lt_of_lt_of_le i.isLt h

theorem known_index_defined_iff (a : BitVec w) (i : BitVec m) :
    (LV.index (LV.ofBV a) (LV.ofBV i)).known = true ↔ i.toNat < w := by
  simp [index_defined_iff, IndexDefined]

theorem all_known_indices_defined_iff (a : BitVec w) :
    (∀ i : BitVec m, (LV.index (LV.ofBV a) (LV.ofBV i)).known = true) ↔
      2 ^ m ≤ w := by
  simp only [known_index_defined_iff]
  exact all_indices_in_range_iff

/-- The complementary parameter region has a representable out-of-range index. -/
theorem exists_out_of_range_iff :
    (∃ i : BitVec m, w ≤ i.toNat) ↔ w < 2 ^ m := by
  constructor
  · rintro ⟨i, hi⟩
    exact Nat.lt_of_le_of_lt hi i.isLt
  · intro h
    refine ⟨BitVec.ofNat m w, ?_⟩
    simp [Nat.mod_eq_of_lt h]

/-- Mux definedness depends only on the chosen branch for a known selector.
An unknown selector requires equal, fully known alternatives. -/
def MuxDefined (c : LV 1) (a b : LV w) : Prop :=
  if c.known then
    if c.val = 1#1 then a.known = true else b.known = true
  else a.known = true ∧ b.known = true ∧ a.val = b.val

theorem mux_unknown_inv (c : LV 1) (a b : LV w) (hc : c.known = false) :
    (LV.mux c a b).inv = (a.val ^^^ b.val) ||| (a.inv ||| b.inv) := by
  simp [LV.mux, hc, BitVec.not_and]

theorem mux_defined_iff (c : LV 1) (a b : LV w) :
    (LV.mux c a b).known = true ↔ MuxDefined c a b := by
  cases hc : c.known
  · rw [MuxDefined, hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [LV.known, beq_iff_eq]
    rw [mux_unknown_inv c a b hc]
    simp [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, and_comm,
      and_left_comm]
  · by_cases hv : c.val = 1#1 <;> simp [MuxDefined, LV.mux, hc, hv]

/-- Per-bit definedness can survive even when other mux output bits are X. -/
theorem mux_unknown_bit_defined_iff (c : LV 1) (a b : LV w)
    (hc : c.known = false) (i : Nat) (hi : i < w) :
    (LV.mux c a b).inv.getLsbD i = false ↔
      a.inv.getLsbD i = false ∧ b.inv.getLsbD i = false ∧
      a.val.getLsbD i = b.val.getLsbD i := by
  rw [mux_unknown_inv c a b hc]
  cases ha : a.val[i] <;> cases hb : b.val[i] <;>
    cases hia : a.inv[i] <;> cases hib : b.inv[i] <;>
    simp [hi, ha, hb, hia, hib]

/-- Identical known alternatives determine the value even with an X/Z selector. -/
theorem mux_same_known (c : LV 1) (a : BitVec w) :
    LV.mux c (LV.ofBV a) (LV.ofBV a) = LV.ofBV a := by
  cases hc : c.known <;> simp [LV.mux, hc, LV.ofBV]

/-- Both alternatives have Z in these positions. -/
def sharedZMask (a b : LV w) : BitVec w := a.val &&& a.inv &&& b.val &&& b.inv

/-- The mux merge observed in ROHD and Icarus: equal Z bits stay Z.
The existing `LV.mux` instead normalizes these merged bits to X. -/
def lvMuxPreserveZ (c : LV 1) (a b : LV w) : LV w :=
  let sameRails := ~~~(a.val ^^^ b.val) &&& ~~~(a.inv ^^^ b.inv)
  let sameKnown := ~~~(a.val ^^^ b.val) &&& ~~~(a.inv ||| b.inv)
  LV.ite c.known (LV.ite (c.val == 1#1) a b)
    ⟨a.val &&& sameRails, ~~~sameKnown⟩

/-- The two mux interpretations have identical definedness, including in
the region where one preserves Z and the other produces X. -/
theorem mux_preserveZ_inv (c : LV 1) (a b : LV w) :
    (lvMuxPreserveZ c a b).inv = (LV.mux c a b).inv := by
  cases hc : c.known <;> simp [LV.mux, lvMuxPreserveZ, hc]

theorem mux_preserveZ_defined_iff (c : LV 1) (a b : LV w) :
    (lvMuxPreserveZ c a b).known = true ↔ MuxDefined c a b := by
  change ((lvMuxPreserveZ c a b).inv == 0#w) = true ↔ _
  rw [mux_preserveZ_inv]
  exact mux_defined_iff c a b

/-- Exact difference, not a normalization of replay's expected outputs. -/
theorem mux_preserveZ_difference (c : LV 1) (a b : LV w)
    (hc : c.known = false) :
    (LV.mux c a b).val ^^^ (lvMuxPreserveZ c a b).val = sharedZMask a b ∧
    (LV.mux c a b).inv = (lvMuxPreserveZ c a b).inv := by
  constructor
  · ext i hi
    cases ha : a.val[i] <;> cases hb : b.val[i] <;>
      cases hia : a.inv[i] <;> cases hib : b.inv[i] <;>
      simp [LV.mux, lvMuxPreserveZ, sharedZMask, hc, ha, hb, hia, hib]
  · simp [LV.mux, lvMuxPreserveZ, hc]

/-- Exact agreement region with the ROHD/Icarus mux merge. -/
theorem mux_preserveZ_agrees_iff (c : LV 1) (a b : LV w) :
    LV.mux c a b = lvMuxPreserveZ c a b ↔
      c.known = true ∨ sharedZMask a b = 0#w := by
  cases hc : c.known
  · have hd := mux_preserveZ_difference c a b hc
    simp only [Bool.false_eq_true, false_or]
    constructor
    · intro h
      simpa [h] using hd.1.symm
    · intro h
      apply LV.ext
      · exact BitVec.xor_eq_zero_iff.mp (hd.1.trans h)
      · exact hd.2
  · simp [LV.mux, lvMuxPreserveZ, hc]

/-- Bit positions where both operands are known and disagree. -/
def knownMismatch (a b : LV w) : BitVec w :=
  (a.val ^^^ b.val) &&& ~~~(a.inv ||| b.inv)

def CompareKnown (a b : LV w) : Prop := a.known = true ∧ b.known = true

/-- Equality may be settled by a known mismatch despite unknown other bits. -/
def EqDefined (a b : LV w) : Prop :=
  knownMismatch a b ≠ 0#w ∨ CompareKnown a b

theorem eq_defined_iff (a b : LV w) :
    (LV.eq a b).known = true ↔ EqDefined a b := by
  change (LV.ite (knownMismatch a b != 0#w) (LV.ofBV 0#1)
    (LV.guard (a.known && b.known) 1#1)).known = true ↔ _
  by_cases hm : knownMismatch a b = 0#w <;>
    simp [hm, EqDefined, CompareKnown, guard_defined_iff (by decide : 0 < 1)]

theorem ne_defined_iff (a b : LV w) :
    (LV.ne a b).known = true ↔ EqDefined a b := by
  change (LV.not (LV.eq a b)).known = true ↔ _
  have h : (LV.not (LV.eq a b)).known = (LV.eq a b).known := rfl
  rw [h, eq_defined_iff]

theorem mismatch_of_known (a b : LV w) (h : CompareKnown a b) :
    knownMismatch a b = 0#w ↔ a.val = b.val := by
  have ha : a.inv = 0#w := by simpa [LV.known] using h.1
  have hb : b.inv = 0#w := by simpa [LV.known] using h.2
  simp [knownMismatch, ha, hb, BitVec.xor_eq_zero_iff]

theorem eq_mismatch (a b : LV w) (h : knownMismatch a b ≠ 0#w) :
    LV.eq a b = LV.ofBV 0#1 ∧ LV.ne a b = LV.ofBV 1#1 := by
  simp only [knownMismatch] at h
  have he : LV.eq a b = LV.ofBV 0#1 := by
    simp [LV.eq, bne_iff_ne.mpr h]
  exact ⟨he, by simp [LV.ne, he]⟩

theorem eq_equal (a b : LV w) (h : CompareKnown a b) (he : a.val = b.val) :
    LV.eq a b = LV.ofBV 1#1 ∧ LV.ne a b = LV.ofBV 0#1 := by
  simp [LV.eq, LV.ne, he, h.1, h.2, LV.not, LV.ofBV]

theorem eq_unknown (a b : LV w) (hm : knownMismatch a b = 0#w)
    (hk : ¬ CompareKnown a b) :
    LV.eq a b = LV.allX 1 ∧ LV.ne a b = LV.allX 1 := by
  have hg : (a.known && b.known) = false := by
    simpa [CompareKnown] using hk
  simp only [knownMismatch] at hm
  have he : LV.eq a b = LV.allX 1 := by simp [LV.eq, hm, hg]
  exact ⟨he, by simp [LV.ne, he, LV.not, LV.allX]⟩

/-- The three equality regions are exhaustive and mutually exclusive. -/
theorem eq_regions (a b : LV w) :
    (knownMismatch a b ≠ 0#w ∨
      (CompareKnown a b ∧ a.val = b.val) ∨
      (knownMismatch a b = 0#w ∧ ¬ CompareKnown a b)) ∧
    ¬ (knownMismatch a b ≠ 0#w ∧ CompareKnown a b ∧ a.val = b.val) ∧
    ¬ (knownMismatch a b ≠ 0#w ∧ knownMismatch a b = 0#w) ∧
    ¬ (CompareKnown a b ∧ ¬ CompareKnown a b) := by
  by_cases hm : knownMismatch a b = 0#w <;>
    by_cases hk : CompareKnown a b <;>
    simp_all [mismatch_of_known a b]

/-- The common four-state relational rule, for any two-state predicate. -/
def lvRelation (compare : BitVec w → BitVec w → Bool) (a b : LV w) : LV 1 :=
  LV.guard (a.known && b.known) (BitVec.ofBool (compare a.val b.val))

theorem relation_defined_iff (compare : BitVec w → BitVec w → Bool) (a b : LV w) :
    (lvRelation compare a b).known = true ↔ CompareKnown a b := by
  simp [lvRelation, guard_defined_iff (by decide : 0 < 1), CompareKnown]

theorem relation_normal (compare : BitVec w → BitVec w → Bool) (a b : LV w)
    (h : CompareKnown a b) :
    lvRelation compare a b = LV.ofBV (BitVec.ofBool (compare a.val b.val)) := by
  simp [lvRelation, h.1, h.2]

theorem relation_unknown (compare : BitVec w → BitVec w → Bool) (a b : LV w)
    (h : ¬ CompareKnown a b) : lvRelation compare a b = LV.allX 1 := by
  have hg : (a.known && b.known) = false := by simpa [CompareKnown] using h
  simp [lvRelation, hg]

/-- ROHD's equality evaluator is more pessimistic than generated RTL when a
known mismatching bit accompanies unknown bits elsewhere. -/
def lvEqRohd (a b : LV w) : LV 1 := lvRelation (· == ·) a b

theorem eq_rohd_agrees_iff (a b : LV w) :
    LV.eq a b = lvEqRohd a b ↔ CompareKnown a b ∨ knownMismatch a b = 0#w := by
  by_cases hk : CompareKnown a b
  · have ha : a.inv = 0#w := by simpa [LV.known] using hk.1
    have hb : b.inv = 0#w := by simpa [LV.known] using hk.2
    simp only [hk, true_or, iff_true]
    by_cases hv : a.val = b.val
    · simp [LV.eq, lvEqRohd, lvRelation, hk.1, hk.2, ha, hb, hv]
    · have heq : (a.val == b.val) = false := by simpa using hv
      simp [LV.eq, lvEqRohd, lvRelation, hk.1, hk.2, ha, hb, hv, heq,
        BitVec.xor_eq_zero_iff]
  · rw [lvEqRohd, relation_unknown _ a b hk]
    by_cases hm : knownMismatch a b = 0#w
    · simp [hk, hm, (eq_unknown a b hm hk).1]
    · simp [hk, hm, (eq_mismatch a b hm).1, LV.ofBV, LV.allX]

def lvNeRohd (a b : LV w) : LV 1 := LV.not (lvEqRohd a b)

theorem ne_rohd_agrees_iff (a b : LV w) :
    LV.ne a b = lvNeRohd a b ↔ CompareKnown a b ∨ knownMismatch a b = 0#w := by
  by_cases hk : CompareKnown a b
  · have he := (eq_rohd_agrees_iff a b).mpr (Or.inl hk)
    simp [LV.ne, lvNeRohd, he, hk]
  · by_cases hm : knownMismatch a b = 0#w
    · have he := (eq_rohd_agrees_iff a b).mpr (Or.inr hm)
      simp [LV.ne, lvNeRohd, he, hm]
    · have hr := relation_unknown (fun x y : BitVec w => x == y) a b hk
      simp [lvNeRohd, lvEqRohd, hr, (eq_mismatch a b hm).2, hk, hm,
        LV.not, LV.ofBV, LV.allX]

/-- The source bits retained by a left shift must be known. -/
def ShlRetained (a : LV w) (k : Nat) : Prop :=
  ∀ j, j + k < w → a.inv.getLsbD j = false

/-- The source bits retained by a right shift must be known. -/
def ShrRetained (a : LV w) (k : Nat) : Prop :=
  ∀ j, k ≤ j → j < w → a.inv.getLsbD j = false

theorem shl_mask_zero_iff (mask : BitVec w) (k : Nat) :
    mask <<< k = 0#w ↔ ∀ j, j + k < w → mask.getLsbD j = false := by
  constructor
  · intro h j hj
    have hb := congrArg (fun x : BitVec w => x.getLsbD (j + k)) h
    simpa [hj, show j < w by omega, show ¬ j + k < k by omega] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    by_cases hk : k ≤ i
    · have hb := h (i - k) (by omega)
      have hb' : mask[i - k] = false := by simpa [show i - k < w by omega] using hb
      simp [hi, show ¬ i < k by omega, hb']
    · simp [hi, show i < k by omega]

theorem shr_mask_zero_iff (mask : BitVec w) (k : Nat) :
    mask >>> k = 0#w ↔ ∀ j, k ≤ j → j < w → mask.getLsbD j = false := by
  constructor
  · intro h j hj hw
    have hb := congrArg (fun x : BitVec w => x.getLsbD (j - k)) h
    simpa [show k + (j - k) = j by omega] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    by_cases hb : k + i < w
    · simpa using h (k + i) (by omega) hb
    · simp [BitVec.getLsbD_of_ge _ _ (by omega : w ≤ k + i)]

theorem sar_mask_zero_iff (mask : BitVec w) (k : Nat) :
    mask.sshiftRight k = 0#w ↔
      mask.msb = false ∧ ∀ j, k ≤ j → j < w → mask.getLsbD j = false := by
  constructor
  · intro h
    constructor
    · have hb := congrArg BitVec.msb h
      simpa using hb
    · intro j hj hw
      have hb := congrArg (fun x : BitVec w => x.getLsbD (j - k)) h
      simpa [BitVec.getLsbD_sshiftRight, show ¬ w ≤ j - k by omega,
        show k + (j - k) = j by omega, hw] using hb
  · rintro ⟨hs, h⟩
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    by_cases hb : k + i < w
    · have hbit : mask[k + i] = false := by
        simpa [hb] using h (k + i) (by omega) hb
      simp [BitVec.getLsbD_sshiftRight, show ¬ w ≤ i by omega, hb, hbit]
    · simp [BitVec.getLsbD_sshiftRight, show ¬ w ≤ i by omega, hb, hs]

/-- Known shift amounts move both rails without discarding X/Z distinctions. -/
theorem shifts_known (a : LV w) (s : LV m) (hk : s.known = true) :
    LV.shl a s = LV.shlN a s.val.toNat ∧
    LV.shr a s = LV.shrN a s.val.toNat ∧
    LV.sar a s = LV.sarN a s.val.toNat := by
  simp [LV.shl, LV.shr, LV.sar, hk, LV.shlN, LV.shrN, LV.sarN,
    BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.sshiftRight_eq']

theorem shifts_unknown (a : LV w) (s : LV m) (hk : s.known = false) :
    LV.shl a s = LV.allX w ∧ LV.shr a s = LV.allX w ∧ LV.sar a s = LV.allX w := by
  simp [LV.shl, LV.shr, LV.sar, hk]

/-- Exact full-output definedness, not a requirement that every input bit be known. -/
theorem shifts_defined_iff (hw : 0 < w) (a : LV w) (s : LV m) :
    ((LV.shl a s).known = true ↔ s.known = true ∧ ShlRetained a s.val.toNat) ∧
    ((LV.shr a s).known = true ↔ s.known = true ∧ ShrRetained a s.val.toNat) ∧
    ((LV.sar a s).known = true ↔
      s.known = true ∧ a.inv.msb = false ∧ ShrRetained a s.val.toNat) := by
  cases hk : s.known
  · simp [shifts_unknown a s hk, LV.known, LV.allX,
      BitVec.allOnes_eq_zero_iff, Nat.ne_of_gt hw]
  · rcases shifts_known a s hk with ⟨hl, hr, ha⟩
    simp [hl, hr, ha, LV.shlN, LV.shrN, LV.sarN, LV.known,
      shl_mask_zero_iff, shr_mask_zero_iff, sar_mask_zero_iff, ShlRetained, ShrRetained]

theorem shifts_zero (a : LV w) (s : LV m) (hk : s.known = true)
    (hz : s.val = 0#m) :
    LV.shl a s = a ∧ LV.shr a s = a ∧ LV.sar a s = a := by
  rcases shifts_known a s hk with ⟨hl, hr, ha⟩
  simp [hl, hr, ha, hz, LV.shlN, LV.shrN, LV.sarN]

/-- Overshifting logically produces known zero even from an entirely unknown payload. -/
theorem logical_overshift (a : LV w) (s : LV m) (hk : s.known = true)
    (hb : w ≤ s.val.toNat) :
    LV.shl a s = LV.ofBV 0#w ∧ LV.shr a s = LV.ofBV 0#w := by
  rcases shifts_known a s hk with ⟨hl, hr, _⟩
  simp [hl, hr, LV.shlN, LV.shrN, LV.ofBV,
    BitVec.shiftLeft_eq_zero hb, BitVec.ushiftRight_eq_zero hb]

/-- Arithmetic overshift replicates the sign bit's full state, including Z. -/
theorem arithmetic_overshift (a : LV w) (s : LV m) (hk : s.known = true)
    (hb : w ≤ s.val.toNat) :
    LV.sar a s = ⟨BitVec.fill w a.val.msb, BitVec.fill w a.inv.msb⟩ := by
  rw [(shifts_known a s hk).2.2]
  ext i hi <;>
    simp [LV.sarN, BitVec.getElem_sshiftRight, show ¬ s.val.toNat + i < w by omega]

theorem shift_amount_regions (w : Nat) (s : LV m) :
    s.known = false ∨ (s.known = true ∧ s.val.toNat = 0) ∨
      (s.known = true ∧ 0 < s.val.toNat ∧ s.val.toNat < w) ∨
      (s.known = true ∧ w ≤ s.val.toNat) := by
  cases hk : s.known <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    false_or, true_and, false_and, or_false]
  omega

/-- The factors separating the four amount regions are mutually exclusive
for positive payload widths. -/
theorem shift_amount_disjoint (hw : 0 < w) (s : LV m) :
    ¬ (s.known = false ∧ s.known = true) ∧
    ¬ (s.val.toNat = 0 ∧ 0 < s.val.toNat) ∧
    ¬ (s.val.toNat = 0 ∧ w ≤ s.val.toNat) ∧
    ¬ (s.val.toNat < w ∧ w ≤ s.val.toNat) := by
  cases s.known <;> simp <;> omega

/-- ROHD changes an invalid sign's new fill bits to X; generated RTL and
`LV.sar` preserve a sign Z. Retained payload bits are unchanged. -/
def lvSarRohd (a : LV w) (s : LV m) : LV w :=
  LV.ite s.known
    ⟨if a.inv.msb then Rohd.shr a.val s.val else Rohd.sar a.val s.val,
     Rohd.sar a.inv s.val⟩ (LV.allX w)

theorem sar_rohd_inv (a : LV w) (s : LV m) :
    (lvSarRohd a s).inv = (LV.sar a s).inv := by
  cases hk : s.known <;> simp [lvSarRohd, LV.sar, hk]

theorem sar_rohd_defined_iff (hw : 0 < w) (a : LV w) (s : LV m) :
    (lvSarRohd a s).known = true ↔
      s.known = true ∧ a.inv.msb = false ∧ ShrRetained a s.val.toNat := by
  change ((lvSarRohd a s).inv == 0#w) = true ↔ _
  rw [sar_rohd_inv]
  exact (shifts_defined_iff hw a s).2.2

theorem sar_rohd_agrees_iff (hw : 0 < w) (a : LV w) (s : LV m) :
    LV.sar a s = lvSarRohd a s ↔
      s.known = false ∨ s.val.toNat = 0 ∨ a.inv.msb = false ∨ a.val.msb = false := by
  cases hk : s.known
  · simp [LV.sar, lvSarRohd, hk]
  · cases hi : a.inv.msb
    · simp [LV.sar, lvSarRohd, hk, hi]
    · cases hv : a.val.msb
      · simp [LV.sar, lvSarRohd, hk, hi, hv, BitVec.sshiftRight_eq',
          BitVec.sshiftRight_eq_of_msb_false]
      · by_cases hz : s.val.toNat = 0
        · simp [LV.sar, lvSarRohd, hk, hi, hz, BitVec.ushiftRight_eq',
            BitVec.sshiftRight_eq']
        · have hb : (Rohd.shr a.val s.val).msb = false := by
            rw [Rohd.shr_eq, BitVec.ushiftRight_eq', BitVec.msb_eq_getLsbD_last]
            simp [BitVec.getLsbD_of_ge _ _ (by omega : w ≤ s.val.toNat + (w - 1))]
          have hn : LV.sar a s ≠ lvSarRohd a s := by
            intro he
            have hm := congrArg (fun x : LV w => x.val.msb) he
            apply hz
            simpa [LV.sar, lvSarRohd, hk, hi, hv, hb, BitVec.sshiftRight_eq'] using hm
          simp [hz, hn]

/-- Four-state power is guarded arithmetic, including at a zero exponent. -/
def lvPow (a b : LV w) : LV w :=
  LV.guard (a.known && b.known) (Rohd.pow a.val b.val)

theorem power_defined_iff (hw : 0 < w) (a b : LV w) :
    (lvPow a b).known = true ↔ CompareKnown a b := by
  simp [lvPow, guard_defined_iff hw, CompareKnown]

theorem power_normal (a b : LV w) (hk : CompareKnown a b) :
    lvPow a b = LV.ofBV (Rohd.pow a.val b.val) := by
  simp [lvPow, hk.1, hk.2]

theorem power_toNat (a b : LV w) (hk : CompareKnown a b) :
    (lvPow a b).val.toNat = a.val.toNat ^ b.val.toNat % 2 ^ w := by
  simp [power_normal a b hk, Rohd.pow]

theorem power_unknown (a b : LV w) (hk : ¬ CompareKnown a b) :
    lvPow a b = LV.allX w := by
  have hg : (a.known && b.known) = false := by simpa [CompareKnown] using hk
  simp [lvPow, hg]

/-- The known zero-exponent region includes zero to the zeroth power. -/
theorem power_zero_exponent (a b : LV w) (hk : CompareKnown a b) (hz : b.val = 0#w) :
    lvPow a b = LV.ofBV 1#w := by
  simp [power_normal a b hk, Rohd.pow, hz]

theorem power_zero_base (a b : LV w) (hk : CompareKnown a b)
    (ha : a.val = 0#w) (hb : b.val ≠ 0#w) :
    lvPow a b = LV.ofBV 0#w := by
  have he : b.val.toNat ≠ 0 := by
    intro h
    exact hb (BitVec.eq_of_toNat_eq (by simpa using h))
  simp [power_normal a b hk, Rohd.pow, ha, Nat.zero_pow (Nat.pos_of_ne_zero he)]

theorem power_one_base (hw : 0 < w) (a b : LV w) (hk : CompareKnown a b)
    (ha : a.val = 1#w) : lvPow a b = LV.ofBV 1#w := by
  simp [power_normal a b hk, Rohd.pow, ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (Nat.one_lt_two_pow (Nat.ne_of_gt hw))]

theorem power_regions (a b : LV w) :
    ((CompareKnown a b ∧ b.val = 0#w) ∨
      (CompareKnown a b ∧ b.val ≠ 0#w) ∨ ¬ CompareKnown a b) ∧
    ¬ ((CompareKnown a b ∧ b.val = 0#w) ∧ (CompareKnown a b ∧ b.val ≠ 0#w)) ∧
    ¬ (CompareKnown a b ∧ ¬ CompareKnown a b) := by
  by_cases hk : CompareKnown a b <;> by_cases hz : b.val = 0#w <;> simp [hk, hz]

/-- A single output's finite, fully assigned If/Else decision tree.
This models receiver-specific control, not latches or Case/CaseZ matching. -/
inductive IfTree (w : Nat) where
  | value (data : LV w)
  | branch (condition : LV 1) (yes no : IfTree w)

namespace IfTree

/-- Generated RTL takes the else branch for an X/Z condition. -/
def rtl : IfTree w → LV w
  | .value data => data
  | .branch condition yes no => if LV.isTrue condition then yes.rtl else no.rtl

/-- ROHD poisons this receiver when it reaches an X/Z condition. -/
def rohd : IfTree w → LV w
  | .value data => data
  | .branch condition yes no =>
    if condition.known then
      if LV.isTrue condition then yes.rohd else no.rohd
    else LV.allX w

/-- Only controls reached on the selected path must be known.
An unreachable branch does not impose a condition or payload requirement. -/
def controlsKnown : IfTree w → Bool
  | .value _ => true
  | .branch condition yes no =>
    condition.known && if LV.isTrue condition then yes.controlsKnown else no.controlsKnown

/-- ROHD either agrees with the RTL path or produces all X. This holds for
arbitrary finite tree shapes, payload widths and four-state values. -/
theorem poison_refinement (tree : IfTree w) :
    tree.rohd = if tree.controlsKnown then tree.rtl else LV.allX w := by
  induction tree with
  | value data => rfl
  | branch condition yes no hy hn =>
    cases hk : condition.known <;> cases ht : LV.isTrue condition <;>
      simp [rohd, rtl, controlsKnown, hk, ht, hy, hn]

theorem agrees_iff (tree : IfTree w) :
    tree.rtl = tree.rohd ↔ tree.controlsKnown = true ∨ tree.rtl = LV.allX w := by
  rw [poison_refinement]
  cases tree.controlsKnown <;> simp

theorem defined_iff (hw : 0 < w) (tree : IfTree w) :
    tree.rohd.known = true ↔ tree.controlsKnown = true ∧ tree.rtl.known = true := by
  rw [poison_refinement]
  cases tree.controlsKnown <;>
    simp [LV.known, LV.allX, BitVec.allOnes_eq_zero_iff, Nat.ne_of_gt hw]

/-- An unknown root chooses RTL's else subtree, but ROHD stops immediately. -/
theorem unknown_branch (condition : LV 1) (yes no : IfTree w)
    (hk : condition.known = false) :
    (branch condition yes no).rtl = no.rtl ∧
    (branch condition yes no).rohd = LV.allX w := by
  have ht : LV.isTrue condition = false := by
    change (condition.inv == 0#1) = false at hk
    simp [LV.isTrue, hk]
  simp [rtl, rohd, hk, ht]

/-- The RTL output still belongs to the chosen subtree, regardless of
unknown conditions in the unchosen subtree. -/
theorem branch_true (condition : LV 1) (yes no : IfTree w)
    (ht : LV.isTrue condition = true) :
    (branch condition yes no).rtl = yes.rtl := by simp [rtl, ht]

theorem branch_false (condition : LV 1) (yes no : IfTree w)
    (ht : LV.isTrue condition = false) :
    (branch condition yes no).rtl = no.rtl := by simp [rtl, ht]

/-- Exact three-way agreement partition: known reached controls, agreement
at all X despite a reached unknown, or genuine value disagreement. -/
theorem regions (tree : IfTree w) :
    (tree.controlsKnown = true ∨
      (tree.controlsKnown = false ∧ tree.rtl = LV.allX w) ∨
      (tree.controlsKnown = false ∧ tree.rtl ≠ LV.allX w)) ∧
    ¬ (tree.controlsKnown = true ∧ tree.controlsKnown = false) ∧
    ¬ (tree.rtl = LV.allX w ∧ tree.rtl ≠ LV.allX w) := by
  cases tree.controlsKnown <;> by_cases hx : tree.rtl = LV.allX w <;> simp [hx]

end IfTree

/-- A constant CaseZ pattern is admissible in ROHD exactly when it has no X.
Z bits are allowed only for constant patterns, not dynamic item values. -/
def caseZAdmissible (item : LV w) : Bool :=
  item.inv &&& ~~~item.val == 0#w

/-- ROHD's one-sided wildcard comparison, used only after its selector and
pattern admissibility checks. RTL also treats selector Z bits as wildcards. -/
def caseZItemMatch (subject item : LV w) : Bool :=
  ((subject.val ^^^ item.val) ||| (subject.inv ^^^ item.inv)) &&&
    ~~~(item.val &&& item.inv) == 0#w

theorem caseZ_known_match (subject item : LV w) (hk : subject.known = true) :
    LV.matchZ subject item = caseZItemMatch subject item := by
  have hi : subject.inv = 0#w := by simpa [LV.known] using hk
  simp [LV.matchZ, caseZItemMatch, hi]

theorem caseZ_admissible_bits (item : LV w) :
    caseZAdmissible item = true ↔
      ∀ i, i < w → item.inv.getLsbD i = true → item.val.getLsbD i = true := by
  simp only [caseZAdmissible, beq_iff_eq]
  constructor
  · intro h i hi
    have hb := congrArg (fun mask : BitVec w => mask.getLsbD i) h
    simpa [hi, Bool.and_eq_false_iff] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    have hb := h i hi
    simpa [hi, Bool.and_eq_false_iff] using hb

namespace CaseChain

/-- A first-match case arm. Admissibility is pattern knownness for ordinary
Case, true for exact Case, or the constant no-X check for CaseZ. -/
structure Arm (w : Nat) where
  matched : Bool
  admissible : Bool
  value : LV w

def rtl (arms : List (Arm w)) (fallback : LV w) : LV w :=
  match arms with
  | [] => fallback
  | arm :: rest => if arm.matched then arm.value else rtl rest fallback

/-- Only patterns examined before the first matching arm must be admissible. -/
def safePrefix : List (Arm w) → Bool
  | [] => true
  | arm :: rest => arm.admissible && if arm.matched then true else safePrefix rest

def rohdItems (arms : List (Arm w)) (fallback : LV w) : LV w :=
  match arms with
  | [] => fallback
  | arm :: rest =>
    if arm.admissible then
      if arm.matched then arm.value else rohdItems rest fallback
    else LV.allX w

/-- Ordinary Case/CaseZ reject an unknown selector before examining any arm.
Exact Case instead passes true, including for X/Z selectors and patterns. -/
def rohd (selectorSafe : Bool) (arms : List (Arm w)) (fallback : LV w) : LV w :=
  if selectorSafe then rohdItems arms fallback else LV.allX w

theorem items_refinement (arms : List (Arm w)) (fallback : LV w) :
    rohdItems arms fallback = if safePrefix arms then rtl arms fallback else LV.allX w := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    cases ha : arm.admissible <;> cases hm : arm.matched <;>
      simp [rohdItems, safePrefix, rtl, ha, hm, ih]

theorem poison_refinement (selectorSafe : Bool) (arms : List (Arm w)) (fallback : LV w) :
    rohd selectorSafe arms fallback =
      if selectorSafe && safePrefix arms then rtl arms fallback else LV.allX w := by
  cases selectorSafe <;> simp [rohd, items_refinement]

theorem agrees_iff (selectorSafe : Bool) (arms : List (Arm w)) (fallback : LV w) :
    rtl arms fallback = rohd selectorSafe arms fallback ↔
      (selectorSafe && safePrefix arms) = true ∨ rtl arms fallback = LV.allX w := by
  rw [poison_refinement]
  cases selectorSafe && safePrefix arms <;> simp

theorem defined_iff (hw : 0 < w) (selectorSafe : Bool)
    (arms : List (Arm w)) (fallback : LV w) :
    (rohd selectorSafe arms fallback).known = true ↔
      (selectorSafe && safePrefix arms) = true ∧ (rtl arms fallback).known = true := by
  rw [poison_refinement]
  cases selectorSafe && safePrefix arms <;>
    simp [LV.known, LV.allX, BitVec.allOnes_eq_zero_iff, Nat.ne_of_gt hw]

/-- Later patterns, including unknown or overlapping patterns, are irrelevant
once an admissible first match is found. Unique-case checking is excluded. -/
theorem first_match (arm : Arm w) (rest : List (Arm w)) (fallback : LV w)
    (ha : arm.admissible = true) (hm : arm.matched = true) :
    rtl (arm :: rest) fallback = arm.value ∧
    rohdItems (arm :: rest) fallback = arm.value ∧ safePrefix (arm :: rest) = true := by
  simp [rtl, rohdItems, safePrefix, ha, hm]

theorem regions (selectorSafe : Bool) (arms : List (Arm w)) (fallback : LV w) :
    let safe := selectorSafe && safePrefix arms
    (safe = true ∨
      (safe = false ∧ rtl arms fallback = LV.allX w) ∨
      (safe = false ∧ rtl arms fallback ≠ LV.allX w)) ∧
    ¬ (safe = true ∧ safe = false) ∧
    ¬ (rtl arms fallback = LV.allX w ∧ rtl arms fallback ≠ LV.allX w) := by
  dsimp only
  cases selectorSafe && safePrefix arms <;>
    by_cases hx : rtl arms fallback = LV.allX w <;> simp [hx]

/-- Unique Case continues checking patterns after the first match. A second
match poisons the receiver, even when both branches assign identical data. -/
def uniqueScan (found : Option (LV w)) (arms : List (Arm w)) (fallback : LV w) : LV w :=
  match arms with
  | [] => found.getD fallback
  | arm :: rest =>
    if arm.admissible then
      if arm.matched then
        match found with
        | none => uniqueScan (some arm.value) rest fallback
        | some _ => LV.allX w
      else uniqueScan found rest fallback
    else LV.allX w

def scanSafe (seen : Bool) : List (Arm w) → Bool
  | [] => true
  | arm :: rest =>
    arm.admissible && if arm.matched then !seen && scanSafe true rest else scanSafe seen rest

def matchCount : List (Arm w) → Nat
  | [] => 0
  | arm :: rest => (if arm.matched then 1 else 0) + matchCount rest

def allAdmissible : List (Arm w) → Bool
  | [] => true
  | arm :: rest => arm.admissible && allAdmissible rest

theorem scanSafe_count (seen : Bool) (arms : List (Arm w)) :
    scanSafe seen arms = true ↔
      allAdmissible arms = true ∧ matchCount arms + (if seen then 1 else 0) ≤ 1 := by
  induction arms generalizing seen with
  | nil => cases seen <;> simp [scanSafe, allAdmissible, matchCount]
  | cons arm rest ih =>
    cases seen <;> cases ha : arm.admissible <;> cases hm : arm.matched <;>
      simp [scanSafe, allAdmissible, matchCount, ha, hm, ih] <;> omega

theorem unique_safe_iff (selectorSafe : Bool) (arms : List (Arm w)) :
    (selectorSafe && scanSafe false arms) = true ↔
      selectorSafe = true ∧ allAdmissible arms = true ∧ matchCount arms ≤ 1 := by
  simp [scanSafe_count]

theorem uniqueScan_refinement (found : Option (LV w))
    (arms : List (Arm w)) (fallback : LV w) :
    uniqueScan found arms fallback =
      if scanSafe found.isSome arms then found.getD (rtl arms fallback) else LV.allX w := by
  induction arms generalizing found with
  | nil => cases found <;> rfl
  | cons arm rest ih =>
    cases found <;> cases ha : arm.admissible <;> cases hm : arm.matched <;>
      simp [uniqueScan, scanSafe, rtl, ha, hm, ih]

/-- This interpretation includes an explicit fully assigned default.
Without a default, unique Case also poisons a missing match in ROHD. -/
def rohdUnique (selectorSafe : Bool) (arms : List (Arm w)) (fallback : LV w) : LV w :=
  if selectorSafe then uniqueScan none arms fallback else LV.allX w

theorem unique_poison_refinement (selectorSafe : Bool)
    (arms : List (Arm w)) (fallback : LV w) :
    rohdUnique selectorSafe arms fallback =
      if selectorSafe && scanSafe false arms then rtl arms fallback else LV.allX w := by
  cases selectorSafe <;> simp [rohdUnique, uniqueScan_refinement]

theorem unique_agrees_iff (selectorSafe : Bool) (arms : List (Arm w)) (fallback : LV w) :
    rtl arms fallback = rohdUnique selectorSafe arms fallback ↔
      (selectorSafe && scanSafe false arms) = true ∨ rtl arms fallback = LV.allX w := by
  rw [unique_poison_refinement]
  cases selectorSafe && scanSafe false arms <;> simp

theorem unique_defined_iff (hw : 0 < w) (selectorSafe : Bool)
    (arms : List (Arm w)) (fallback : LV w) :
    (rohdUnique selectorSafe arms fallback).known = true ↔
      (selectorSafe && scanSafe false arms) = true ∧ (rtl arms fallback).known = true := by
  rw [unique_poison_refinement]
  cases selectorSafe && scanSafe false arms <;>
    simp [LV.known, LV.allX, BitVec.allOnes_eq_zero_iff, Nat.ne_of_gt hw]

theorem unique_ambiguous (selectorSafe : Bool) (arms : List (Arm w)) (fallback : LV w)
    (hm : 2 ≤ matchCount arms) :
    rohdUnique selectorSafe arms fallback = LV.allX w := by
  have hs : scanSafe false arms = false := by
    cases h : scanSafe false arms
    · rfl
    · have hc := (scanSafe_count false arms).mp h
      simp at hc
      omega
  simp [unique_poison_refinement, hs]

theorem rtl_no_match (arms : List (Arm w)) (fallback : LV w)
    (hm : matchCount arms = 0) : rtl arms fallback = fallback := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    cases h : arm.matched <;> simp [matchCount, h] at hm <;>
      simp [rtl, h, ih hm]

theorem unique_default (selectorSafe : Bool) (arms : List (Arm w)) (fallback : LV w)
    (hs : selectorSafe = true) (ha : allAdmissible arms = true)
    (hm : matchCount arms = 0) :
    rohdUnique selectorSafe arms fallback = fallback := by
  have hp : scanSafe false arms = true := (scanSafe_count false arms).mpr (by simp [ha, hm])
  simp [unique_poison_refinement, hs, hp, rtl_no_match arms fallback hm]

/-- Zero or one match is permitted with a default; two or more is ambiguous. -/
theorem match_count_regions (arms : List (Arm w)) :
    (matchCount arms = 0 ∨ matchCount arms = 1 ∨ 2 ≤ matchCount arms) ∧
    ¬ (matchCount arms = 0 ∧ matchCount arms = 1) ∧
    ¬ (matchCount arms ≤ 1 ∧ 2 ≤ matchCount arms) := by omega

/-- Without a default, priority and unique cases require at least one match.
The supplied prior value comes from an earlier assignment, not a latch. -/
def noDefaultSafe (unique priority selectorSafe : Bool) (arms : List (Arm w)) : Bool :=
  selectorSafe && (if unique then scanSafe false arms else safePrefix arms) &&
    if unique || priority then decide (0 < matchCount arms) else true

def rohdNoDefault (unique priority selectorSafe : Bool) (arms : List (Arm w))
    (prior : LV w) : LV w :=
  if (unique || priority) && decide (matchCount arms = 0) then LV.allX w
  else if unique then rohdUnique selectorSafe arms prior else rohd selectorSafe arms prior

theorem no_default_refinement (unique priority selectorSafe : Bool)
    (arms : List (Arm w)) (prior : LV w) :
    rohdNoDefault unique priority selectorSafe arms prior =
      if noDefaultSafe unique priority selectorSafe arms then rtl arms prior else LV.allX w := by
  cases unique <;> cases priority <;> by_cases hm : matchCount arms = 0 <;>
    simp [rohdNoDefault, noDefaultSafe, poison_refinement,
      unique_poison_refinement, hm, Nat.pos_iff_ne_zero]

theorem no_default_agrees_iff (unique priority selectorSafe : Bool)
    (arms : List (Arm w)) (prior : LV w) :
    rtl arms prior = rohdNoDefault unique priority selectorSafe arms prior ↔
      noDefaultSafe unique priority selectorSafe arms = true ∨ rtl arms prior = LV.allX w := by
  rw [no_default_refinement]
  cases noDefaultSafe unique priority selectorSafe arms <;> simp

theorem no_default_defined_iff (hw : 0 < w) (unique priority selectorSafe : Bool)
    (arms : List (Arm w)) (prior : LV w) :
    (rohdNoDefault unique priority selectorSafe arms prior).known = true ↔
      noDefaultSafe unique priority selectorSafe arms = true ∧ (rtl arms prior).known = true := by
  rw [no_default_refinement]
  cases noDefaultSafe unique priority selectorSafe arms <;>
    simp [LV.known, LV.allX, BitVec.allOnes_eq_zero_iff, Nat.ne_of_gt hw]

theorem no_default_missing (unique priority selectorSafe : Bool)
    (arms : List (Arm w)) (prior : LV w)
    (required : (unique || priority) = true) (missing : matchCount arms = 0) :
    rtl arms prior = prior ∧ rohdNoDefault unique priority selectorSafe arms prior = LV.allX w := by
  simp [rtl_no_match arms prior missing, rohdNoDefault, required, missing]

end CaseChain

namespace FourRegister

/-- One synchronous sampling step, not a clock event or delta-cycle trace. -/
structure Input (w : Nat) where
  data : LV w
  enable : LV 1
  reset : LV 1
  resetValue : LV w

def tree (q : LV w) (i : Input w) : IfTree w :=
  .branch i.reset (.value i.resetValue)
    (.branch i.enable (.value i.data) (.value q))

def rtlNext (q : LV w) (i : Input w) : LV w := (tree q i).rtl
def rohdNext (q : LV w) (i : Input w) : LV w := (tree q i).rohd

def controlsKnown (i : Input w) : Bool :=
  i.reset.known && if LV.isTrue i.reset then true else i.enable.known

def nextKnown (known : Bool) (i : Input w) : Bool :=
  i.reset.known && if LV.isTrue i.reset then i.resetValue.known else
    i.enable.known && if LV.isTrue i.enable then i.data.known else known

theorem next_known (hw : 0 < w) (q : LV w) (i : Input w) :
    (rohdNext q i).known = nextKnown q.known i := by
  have hx : (LV.allX w).known = false := by
    simp [LV.known, LV.allX, BitVec.allOnes_eq_zero_iff, Nat.ne_of_gt hw]
  cases hr : i.reset.known <;> cases ht : LV.isTrue i.reset <;>
    cases he : i.enable.known <;> cases hu : LV.isTrue i.enable <;>
    simp [rohdNext, tree, IfTree.rohd, nextKnown, hr, ht, he, hu, hx]

theorem step_agrees (q : LV w) (i : Input w) (hk : controlsKnown i = true) :
    rtlNext q i = rohdNext q i := by
  apply (IfTree.agrees_iff (tree q i)).mpr
  left
  simpa [tree, IfTree.controlsKnown, controlsKnown] using hk

def rtlRun (q : LV w) (inputs : List (Input w)) : LV w := inputs.foldl rtlNext q
def rohdRun (q : LV w) (inputs : List (Input w)) : LV w := inputs.foldl rohdNext q

/-- Exact definedness at the end of any history, including poison and recovery. -/
theorem run_known (hw : 0 < w) (q : LV w) (inputs : List (Input w)) :
    (rohdRun q inputs).known = inputs.foldl nextKnown q.known :=
  runState_refines rohdNext nextKnown LV.known (next_known hw) q inputs

/-- Equal initial rails and known reached controls suffice for whole-history
agreement. Unknown or Z payloads are allowed; this is not a two-state theorem. -/
theorem runs_agree (q : LV w) (inputs : List (Input w))
    (hk : ∀ i ∈ inputs, controlsKnown i = true) :
    rtlRun q inputs = rohdRun q inputs := by
  induction inputs generalizing q with
  | nil => rfl
  | cons i rest ih =>
    have hs := step_agrees q i (hk i (by simp))
    simpa only [rtlRun, rohdRun, List.foldl_cons, hs] using
      ih (rohdNext q i) (fun j hj => hk j (by simp [hj]))

theorem rtl_reset (q : LV w) (i : Input w) :
    rtlNext q {i with reset := LV.ofBV 1#1} = i.resetValue := by
  simp [rtlNext, tree, IfTree.rtl, LV.isTrue]

theorem rohd_reset (q : LV w) (i : Input w) :
    rohdNext q {i with reset := LV.ofBV 1#1} = i.resetValue := by
  simp [rohdNext, tree, IfTree.rohd, LV.isTrue]

theorem capture (q : LV w) (i : Input w) :
    rtlNext q {i with reset := LV.ofBV 0#1, enable := LV.ofBV 1#1} = i.data ∧
    rohdNext q {i with reset := LV.ofBV 0#1, enable := LV.ofBV 1#1} = i.data := by
  simp [rtlNext, rohdNext, tree, IfTree.rtl, IfTree.rohd, LV.isTrue]

/-- A disabled interval preserves poison too; a stall does not repair history. -/
theorem stalled (q : LV w) (i : Input w) (n : Nat) :
    rohdRun q (List.replicate n
      {i with reset := LV.ofBV 0#1, enable := LV.ofBV 0#1}) = q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [rohdRun, List.replicate_succ, rohdNext, tree, IfTree.rohd, LV.isTrue] using ih

/-- A reset erases arbitrary prior backend divergence. Future agreement needs
only known reached controls, not known payloads or an equal power-up state. -/
theorem reset_recovery (rtlInitial rohdInitial : LV w)
    (before suffix : List (Input w)) (i : Input w)
    (hk : ∀ j ∈ suffix, controlsKnown j = true) :
    rtlRun rtlInitial (before ++ {i with reset := LV.ofBV 1#1} :: suffix) =
      rohdRun rohdInitial (before ++ {i with reset := LV.ofBV 1#1} :: suffix) := by
  simpa only [rtlRun, rohdRun, List.foldl_append, List.foldl_cons, rtl_reset, rohd_reset] using
    runs_agree i.resetValue suffix hk

theorem capture_recovery (rtlInitial rohdInitial : LV w)
    (before suffix : List (Input w)) (i : Input w)
    (hk : ∀ j ∈ suffix, controlsKnown j = true) :
    rtlRun rtlInitial
        (before ++ {i with reset := LV.ofBV 0#1, enable := LV.ofBV 1#1} :: suffix) =
      rohdRun rohdInitial
        (before ++ {i with reset := LV.ofBV 0#1, enable := LV.ofBV 1#1} :: suffix) := by
  have hr (q : LV w) :
      rtlNext q {i with reset := LV.ofBV 0#1, enable := LV.ofBV 1#1} = i.data :=
    (capture q i).1
  have hh (q : LV w) :
      rohdNext q {i with reset := LV.ofBV 0#1, enable := LV.ofBV 1#1} = i.data :=
    (capture q i).2
  simpa only [rtlRun, rohdRun, List.foldl_append, List.foldl_cons, hr, hh] using
    runs_agree i.data suffix hk

end FourRegister

namespace FourEvent

structure State (w : Nat) where
  clock : LV 1
  value : LV w

structure Input (w : Nat) where
  clock : LV 1
  sample : FourRegister.Input w

/-- Settled input events, with one direct trigger and no delta-cycle races. -/
def rtlNext (rising : Bool) (s : State w) (i : Input w) : State w :=
  ⟨i.clock, if LV.edge rising s.clock i.clock then
    FourRegister.rtlNext s.value i.sample else s.value⟩

/-- ROHD runs a changed invalid trigger by poisoning its receivers, rather
than by SystemVerilog's partial-edge rule. A held trigger does not execute. -/
def rohdNext (rising : Bool) (s : State w) (i : Input w) : State w :=
  ⟨i.clock, if s.clock = i.clock then s.value else
    if s.clock.known && i.clock.known then
      if LV.edge rising s.clock i.clock then FourRegister.rohdNext s.value i.sample
      else s.value
    else LV.allX w⟩

theorem rtl_hold (rising : Bool) (s : State w) (i : Input w)
    (he : LV.edge rising s.clock i.clock = false) :
    (rtlNext rising s i).value = s.value ∧ (rtlNext rising s i).clock = i.clock := by
  simp [rtlNext, he]

theorem held_clock (rising : Bool) (s : State w) (i : Input w)
    (hc : s.clock = i.clock) :
    (rtlNext rising s i).value = s.value ∧ (rohdNext rising s i).value = s.value := by
  simp [rtlNext, rohdNext, hc]

theorem rohd_invalid (rising : Bool) (s : State w) (i : Input w)
    (hc : s.clock ≠ i.clock) (hk : (s.clock.known && i.clock.known) = false) :
    (rohdNext rising s i).value = LV.allX w := by simp [rohdNext, hc, hk]

theorem invalid_agrees_iff (rising : Bool) (s : State w) (i : Input w)
    (hc : s.clock ≠ i.clock) (hk : (s.clock.known && i.clock.known) = false) :
    (rtlNext rising s i).value = (rohdNext rising s i).value ↔
      (if LV.edge rising s.clock i.clock then FourRegister.rtlNext s.value i.sample
        else s.value) = LV.allX w := by simp [rtlNext, rohdNext, hc, hk]

theorem next_agrees (rising : Bool) (s : State w) (i : Input w)
    (hk : (s.clock.known && i.clock.known) = true)
    (hs : FourRegister.controlsKnown i.sample = true) :
    rtlNext rising s i = rohdNext rising s i := by
  by_cases hc : s.clock = i.clock
  · simp [rtlNext, rohdNext, hc]
  · simp [rtlNext, rohdNext, hc, hk, FourRegister.step_agrees s.value i.sample hs]

/-- Arbitrary event counts, both clock polarities and symbolic payload width.
This sufficient agreement region requires known triggers, not known data. -/
theorem runs_agree (rising : Bool) (s : State w) (events : List (Input w))
    (hc : s.clock.known = true)
    (hs : ∀ i ∈ events, i.clock.known = true ∧ FourRegister.controlsKnown i.sample = true) :
    events.foldl (rtlNext rising) s = events.foldl (rohdNext rising) s := by
  induction events generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have hi := hs i (by simp)
    have he := next_agrees rising s i (by simp [hc, hi.1]) hi.2
    simpa only [List.foldl_cons, he] using ih (rohdNext rising s i)
      (by simpa [rohdNext] using hi.1) (fun j hj => hs j (by simp [hj]))

end FourEvent

namespace FourAsync

structure State (w : Nat) where
  clock : LV 1
  reset : LV 1
  value : LV w

abbrev Input (w : Nat) := FourEvent.Input w

def triggered (rising : Bool) (s : State w) (i : Input w) : Bool :=
  LV.edge rising s.clock i.clock || LV.edge true s.reset i.sample.reset

def triggersKnown (s : State w) (i : Input w) : Bool :=
  s.clock.known && i.clock.known && s.reset.known && i.sample.reset.known

/-- Stored state, not a combinational reset-level mask. The reset branch is
evaluated only when a clock or reset edge executes the block. -/
def rtlNext (rising : Bool) (s : State w) (i : Input w) : State w :=
  ⟨i.clock, i.sample.reset, if triggered rising s i then
    FourRegister.rtlNext s.value i.sample else s.value⟩

/-- If either trigger changes, ROHD checks the validity of both triggers,
including an unchanged invalid clock or reset, before executing the body. -/
def rohdNext (rising : Bool) (s : State w) (i : Input w) : State w :=
  ⟨i.clock, i.sample.reset,
    if s.clock = i.clock ∧ s.reset = i.sample.reset then s.value else
    if triggersKnown s i then
      if triggered rising s i then FourRegister.rohdNext s.value i.sample else s.value
    else LV.allX w⟩

theorem held (rising : Bool) (s : State w) (i : Input w)
    (hc : s.clock = i.clock) (hr : s.reset = i.sample.reset) :
    (rtlNext rising s i).value = s.value ∧ (rohdNext rising s i).value = s.value := by
  simp [rtlNext, rohdNext, triggered, hc, hr]

theorem rohd_invalid (rising : Bool) (s : State w) (i : Input w)
    (he : ¬ (s.clock = i.clock ∧ s.reset = i.sample.reset))
    (hk : triggersKnown s i = false) :
    (rohdNext rising s i).value = LV.allX w := by simp [rohdNext, he, hk]

theorem invalid_agrees_iff (rising : Bool) (s : State w) (i : Input w)
    (he : ¬ (s.clock = i.clock ∧ s.reset = i.sample.reset))
    (hk : triggersKnown s i = false) :
    (rtlNext rising s i).value = (rohdNext rising s i).value ↔
      (rtlNext rising s i).value = LV.allX w := by rw [rohd_invalid rising s i he hk]

theorem next_agrees (rising : Bool) (s : State w) (i : Input w)
    (hk : triggersKnown s i = true) (hs : FourRegister.controlsKnown i.sample = true) :
    rtlNext rising s i = rohdNext rising s i := by
  by_cases he : s.clock = i.clock ∧ s.reset = i.sample.reset
  · simp [rtlNext, rohdNext, triggered, he.1, he.2]
  · simp [rtlNext, rohdNext, he, hk, FourRegister.step_agrees s.value i.sample hs]

theorem runs_agree (rising : Bool) (s : State w) (events : List (Input w))
    (hc : s.clock.known = true) (hr : s.reset.known = true)
    (hs : ∀ i ∈ events, i.clock.known = true ∧ FourRegister.controlsKnown i.sample = true) :
    events.foldl (rtlNext rising) s = events.foldl (rohdNext rising) s := by
  induction events generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have hi := hs i (by simp)
    have hir : i.sample.reset.known = true := by
      cases h : i.sample.reset.known
      · simp [FourRegister.controlsKnown, h] at hi
      · rfl
    have he := next_agrees rising s i (by simp [triggersKnown, hc, hr, hi.1, hir]) hi.2
    simpa only [List.foldl_cons, he] using ih (rohdNext rising s i)
      (by simpa [rohdNext] using hi.1) (by simpa [rohdNext] using hir)
      (fun j hj => hs j (by simp [hj]))

theorem assertion (rising : Bool) (s : State w) (i : Input w)
    (hc : s.clock.known = true) :
    (rtlNext rising {s with reset := LV.ofBV 0#1}
      {i with clock := s.clock, sample := {i.sample with reset := LV.ofBV 1#1}}).value =
        i.sample.resetValue ∧
    (rohdNext rising {s with reset := LV.ofBV 0#1}
      {i with clock := s.clock, sample := {i.sample with reset := LV.ofBV 1#1}}).value =
        i.sample.resetValue := by
  simp [rtlNext, rohdNext, triggered, triggersKnown, hc, LV.edge_known,
    FourRegister.rtl_reset, FourRegister.rohd_reset]

theorem release (rising : Bool) (s : State w) (i : Input w)
    (hc : s.clock.known = true) :
    (rtlNext rising {s with reset := LV.ofBV 1#1}
      {i with clock := s.clock, sample := {i.sample with reset := LV.ofBV 0#1}}).value =
        s.value ∧
    (rohdNext rising {s with reset := LV.ofBV 1#1}
      {i with clock := s.clock, sample := {i.sample with reset := LV.ofBV 0#1}}).value =
        s.value := by
  simp [rtlNext, rohdNext, triggered, triggersKnown, hc, LV.edge_known]

def normalize (i : Input w) : Input w :=
  {i with clock := LV.ofBV 0#1, sample := {i.sample with reset := LV.ofBV 0#1}}

def assertReset (i : Input w) : Input w :=
  {i with clock := LV.ofBV 0#1, sample := {i.sample with reset := LV.ofBV 1#1}}

/-- Recovery needs valid trigger history: first normalize both triggers,
then assert reset. Even a held invalid clock otherwise prevents ROHD recovery. -/
theorem reset_recovery (rising : Bool) (a b : State w) (i : Input w) :
    rtlNext rising (rtlNext rising a (normalize i)) (assertReset i) =
      ⟨LV.ofBV 0#1, LV.ofBV 1#1, i.sample.resetValue⟩ ∧
    rohdNext rising (rohdNext rising b (normalize i)) (assertReset i) =
      ⟨LV.ofBV 0#1, LV.ofBV 1#1, i.sample.resetValue⟩ := by
  simp [rtlNext, rohdNext, triggered, triggersKnown, normalize, assertReset,
    LV.edge_known, FourRegister.rtl_reset, FourRegister.rohd_reset]

theorem recovery_after_prefix (rising : Bool) (a b : State w)
    (before suffix : List (Input w)) (i : Input w)
    (hs : ∀ j ∈ suffix, j.clock.known = true ∧ FourRegister.controlsKnown j.sample = true) :
    (before ++ normalize i :: assertReset i :: suffix).foldl (rtlNext rising) a =
      (before ++ normalize i :: assertReset i :: suffix).foldl (rohdNext rising) b := by
  simp only [List.foldl_append, List.foldl_cons]
  have h := reset_recovery rising (before.foldl (rtlNext rising) a)
    (before.foldl (rohdNext rising) b) i
  rw [h.1, h.2]
  exact runs_agree rising _ suffix (by simp [LV.known, LV.ofBV])
    (by simp [LV.known, LV.ofBV]) hs

end FourAsync

end Rohd.Spec
