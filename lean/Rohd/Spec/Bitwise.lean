-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Bitwise.lean
-- Symbolic four-state bitwise and reduction contracts for downstream reuse.
--
-- 2026 December 3
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.FourStateRegions
import Rohd.Spec.Gates

namespace Rohd.Spec

def BitKnown (a : LV w) (i : Fin w) : Prop := a.inv.getLsbD i.val = false
def BitZero (a : LV w) (i : Fin w) : Prop :=
  BitKnown a i ∧ a.val.getLsbD i.val = false
def BitOne (a : LV w) (i : Fin w) : Prop :=
  BitKnown a i ∧ a.val.getLsbD i.val = true
def HasZero (a : LV w) : Prop := ∃ i, BitZero a i
def HasOne (a : LV w) : Prop := ∃ i, BitOne a i

theorem known_iff_bits (a : LV w) :
    a.known = true ↔ ∀ i, BitKnown a i := by
  simp only [LV.known, beq_iff_eq]
  constructor
  · intro h i
    simp [BitKnown, h]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa [BitKnown] using h ⟨i, hi⟩

theorem not_bit_known (a : LV w) (i : Fin w) :
    BitKnown (LV.not a) i ↔ BitKnown a i := Iff.rfl

theorem not_bit_one (a : LV w) (i : Fin w) :
    (LV.not a).val.getLsbD i.val = true ↔ BitZero a i := by
  simp [LV.not, BitZero, BitKnown, i.isLt, and_comm]

theorem and_bit_known (a b : LV w) (i : Fin w) :
    BitKnown (LV.and a b) i ↔
      (BitKnown a i ∧ BitKnown b i) ∨ BitZero a i ∨ BitZero b i := by
  cases ha : a.inv[i.val] <;> cases hb : b.inv[i.val] <;>
    cases va : a.val[i.val] <;> cases vb : b.val[i.val] <;>
    simp [BitKnown, BitZero, LV.and, i.isLt, ha, hb, va, vb]

theorem or_bit_known (a b : LV w) (i : Fin w) :
    BitKnown (LV.or a b) i ↔
      (BitKnown a i ∧ BitKnown b i) ∨ BitOne a i ∨ BitOne b i := by
  cases ha : a.inv[i.val] <;> cases hb : b.inv[i.val] <;>
    cases va : a.val[i.val] <;> cases vb : b.val[i.val] <;>
    simp [BitKnown, BitOne, LV.or, i.isLt, ha, hb, va, vb]

theorem xor_bit_known (a b : LV w) (i : Fin w) :
    BitKnown (LV.xor a b) i ↔ BitKnown a i ∧ BitKnown b i := by
  simp [BitKnown, LV.xor]

theorem xor_bit_one (a b : LV w) (i : Fin w) :
    (LV.xor a b).val.getLsbD i.val = true ↔
      BitKnown a i ∧ BitKnown b i ∧ a.val.getLsbD i.val ≠ b.val.getLsbD i.val := by
  cases ha : a.inv[i.val] <;> cases hb : b.inv[i.val] <;>
    cases va : a.val[i.val] <;> cases vb : b.val[i.val] <;>
    simp [BitKnown, LV.xor, i.isLt, ha, hb, va, vb]

theorem and_bit_one (a b : LV w) (i : Fin w) :
    (LV.and a b).val.getLsbD i.val = true ↔ BitOne a i ∧ BitOne b i := by
  cases ha : a.inv[i.val] <;> cases hb : b.inv[i.val] <;>
    cases va : a.val[i.val] <;> cases vb : b.val[i.val] <;>
    simp [BitKnown, BitOne, LV.and, i.isLt, ha, hb, va, vb]

theorem or_bit_one (a b : LV w) (i : Fin w) :
    (LV.or a b).val.getLsbD i.val = true ↔ BitOne a i ∨ BitOne b i := by
  cases ha : a.inv[i.val] <;> cases hb : b.inv[i.val] <;>
    cases va : a.val[i.val] <;> cases vb : b.val[i.val] <;>
    simp [BitKnown, BitOne, LV.or, i.isLt, ha, hb, va, vb]

theorem not_defined_iff (a : LV w) :
    (LV.not a).known = true ↔ a.known = true := Iff.rfl

theorem and_defined_iff (a b : LV w) :
    (LV.and a b).known = true ↔
      ∀ i, (BitKnown a i ∧ BitKnown b i) ∨ BitZero a i ∨ BitZero b i := by
  simp only [known_iff_bits, and_bit_known]

theorem or_defined_iff (a b : LV w) :
    (LV.or a b).known = true ↔
      ∀ i, (BitKnown a i ∧ BitKnown b i) ∨ BitOne a i ∨ BitOne b i := by
  simp only [known_iff_bits, or_bit_known]

theorem xor_defined_iff (a b : LV w) :
    (LV.xor a b).known = true ↔ a.known = true ∧ b.known = true := by
  simp only [known_iff_bits, xor_bit_known]
  constructor
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · rintro ⟨ha, hb⟩ i
    exact ⟨ha i, hb i⟩

/-- Boolean operators read Z as X; even a double negation normalizes it. -/
def normalize (a : LV w) : LV w := ⟨a.val &&& ~~~a.inv, a.inv⟩

theorem normalize_known (a : LV w) : (normalize a).known = a.known := rfl

theorem bitwise_no_z (a b : LV w) :
    (LV.not a).val &&& (LV.not a).inv = 0#w ∧
    (LV.and a b).val &&& (LV.and a b).inv = 0#w ∧
    (LV.or a b).val &&& (LV.or a b).inv = 0#w ∧
    (LV.xor a b).val &&& (LV.xor a b).inv = 0#w := by
  repeat' apply And.intro
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases ha : a.inv[i] <;> cases hb : b.inv[i] <;>
      cases va : a.val[i] <;> cases vb : b.val[i] <;>
      simp [LV.not, LV.and, LV.or, LV.xor, hi, ha, hb, va, vb]

theorem not_not_normalizes (a : LV w) : LV.not (LV.not a) = normalize a := by
  apply LV.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases hv : a.val[i] <;> cases hx : a.inv[i] <;>
      simp [LV.not, normalize, hi, hv, hx]
  · rfl

theorem xor_zero_normalizes (a : LV w) :
    LV.xor a (LV.ofBV 0#w) = normalize a := by
  apply LV.ext <;> simp [LV.xor, LV.ofBV, normalize]

theorem and_zero (a : LV w) : LV.and a (LV.ofBV 0#w) = LV.ofBV 0#w := by
  apply LV.ext <;> simp [LV.and, LV.ofBV]

theorem or_ones (a : LV w) :
    LV.or a (LV.ofBV (BitVec.allOnes w)) = LV.ofBV (BitVec.allOnes w) := by
  apply LV.ext <;> simp [LV.or, LV.ofBV]

theorem bits_nonzero_iff (a : BitVec w) :
    a ≠ 0#w ↔ ∃ i : Fin w, a.getLsbD i.val = true := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro h
    apply hn
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb : a.getLsbD i = false :=
      Bool.eq_false_iff.mpr (fun hb => h ⟨⟨i, hi⟩, hb⟩)
    simp [hb]
  · rintro ⟨i, hi⟩ hz
    simp [hz] at hi

theorem zero_mask_iff (a : LV w) :
    ~~~a.val &&& ~~~a.inv ≠ 0#w ↔ HasZero a := by
  rw [bits_nonzero_iff]
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩ <;>
    simpa [BitZero, BitKnown, i.isLt, and_comm] using hi

theorem one_mask_iff (a : LV w) :
    a.val &&& ~~~a.inv ≠ 0#w ↔ HasOne a := by
  rw [bits_nonzero_iff]
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩ <;>
    simpa [BitOne, BitKnown, i.isLt, and_comm] using hi

theorem andR_defined_iff (a : LV w) :
    (LV.andR a).known = true ↔ HasZero a ∨ a.known = true := by
  by_cases hz : ~~~a.val &&& ~~~a.inv = 0#w <;>
    cases hk : a.known <;>
    simp [LV.andR, hz, hk, ← zero_mask_iff,
      show (LV.allX 1).known = false from rfl]

theorem orR_defined_iff (a : LV w) :
    (LV.orR a).known = true ↔ HasOne a ∨ a.known = true := by
  by_cases ho : a.val &&& ~~~a.inv = 0#w <;>
    cases hk : a.known <;>
    simp [LV.orR, ho, hk, ← one_mask_iff,
      show (LV.allX 1).known = false from rfl]

theorem andR_zero_iff (a : LV w) :
    LV.andR a = LV.ofBV 0#1 ↔ HasZero a := by
  by_cases hz : ~~~a.val &&& ~~~a.inv = 0#w <;>
    cases hk : a.known <;>
    simp [LV.andR, hz, hk, ← zero_mask_iff, LV.allX, LV.ofBV]

theorem orR_one_iff (a : LV w) :
    LV.orR a = LV.ofBV 1#1 ↔ HasOne a := by
  by_cases ho : a.val &&& ~~~a.inv = 0#w <;>
    cases hk : a.known <;>
    simp [LV.orR, ho, hk, ← one_mask_iff, LV.allX, LV.ofBV]

theorem andR_one_iff (a : LV w) :
    LV.andR a = LV.ofBV 1#1 ↔ ¬ HasZero a ∧ a.known = true := by
  by_cases hz : ~~~a.val &&& ~~~a.inv = 0#w <;>
    cases hk : a.known <;>
    simp [LV.andR, hz, hk, ← zero_mask_iff, LV.allX, LV.ofBV]

theorem orR_zero_iff (a : LV w) :
    LV.orR a = LV.ofBV 0#1 ↔ ¬ HasOne a ∧ a.known = true := by
  by_cases ho : a.val &&& ~~~a.inv = 0#w <;>
    cases hk : a.known <;>
    simp [LV.orR, ho, hk, ← one_mask_iff, LV.allX, LV.ofBV]

theorem andR_unknown (a : LV w) (hz : ¬ HasZero a) (hk : a.known = false) :
    LV.andR a = LV.allX 1 := by
  have hm := (not_congr (zero_mask_iff a)).mpr hz
  simp [LV.andR, hm, hk]

theorem orR_unknown (a : LV w) (ho : ¬ HasOne a) (hk : a.known = false) :
    LV.orR a = LV.allX 1 := by
  have hm := (not_congr (one_mask_iff a)).mpr ho
  simp [LV.orR, hm, hk]

def lvXorReduce (a : LV w) : LV 1 :=
  LV.guard a.known (BitVec.ofBool (parity a.val))

theorem xorR_defined_iff (a : LV w) :
    (lvXorReduce a).known = true ↔ a.known = true := by
  exact guard_defined_iff (by decide) _ _

theorem xorR_unknown (a : LV w) (hk : a.known = false) :
    lvXorReduce a = LV.allX 1 := by simp [lvXorReduce, hk]

theorem xorR_ofBV (a : BitVec w) :
    lvXorReduce (LV.ofBV a) = LV.ofBV (BitVec.ofBool (parity a)) := by
  simp [lvXorReduce]

end Rohd.Spec
