-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ArrayAlgebra.lean
-- Count-independent composition laws for matrix transformations.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.ArrayMap
import Rohd.Spec.ArrayTranspose
import Rohd.Spec.ArrayIndex

namespace Rohd.Spec

def matrixMap (rows cols : Nat) (f : BitVec w → BitVec w)
    (packed : BitVec (rows * (cols * w))) : BitVec (rows * (cols * w)) :=
  BitVec.cast (Nat.mul_assoc rows cols w)
    (mapFields (rows * cols) f (BitVec.cast (Nat.mul_assoc rows cols w).symm packed))

def matrixMapFour (rows cols : Nat) (f : LV w → LV w)
    (packed : LV (rows * (cols * w))) : LV (rows * (cols * w)) :=
  LV.cast (Nat.mul_assoc rows cols w)
    (mapFieldsFour (rows * cols) f (LV.cast (Nat.mul_assoc rows cols w).symm packed))

theorem matrixMapFour_allX (f : LV w → LV w) (strict : f (LV.allX w) = LV.allX w) :
    matrixMapFour rows cols f (LV.allX (rows * (cols * w))) =
      LV.allX (rows * (cols * w)) := by
  have castX {a b : Nat} (h : a = b) : LV.cast h (LV.allX a) = LV.allX b := by
    cases h
    rfl
  simp only [matrixMapFour, castX, mapFieldsFour_allX f strict]

theorem matrixMap_fusion (f g : BitVec w → BitVec w)
    (packed : BitVec (rows * (cols * w))) :
    matrixMap rows cols g (matrixMap rows cols f packed) =
      matrixMap rows cols (fun element => g (f element)) packed := by
  simp [matrixMap, mapFields_fusion]

theorem matrixMapFour_fusion (f g : LV w → LV w)
    (packed : LV (rows * (cols * w))) :
    matrixMapFour rows cols g (matrixMapFour rows cols f packed) =
      matrixMapFour rows cols (fun element => g (f element)) packed := by
  have cancel (bits : LV (rows * cols * w)) :
      LV.cast (Nat.mul_assoc rows cols w).symm
        (LV.cast (Nat.mul_assoc rows cols w) bits) = bits := by
    apply LV.ext <;> simp [LV.cast]
  simp only [matrixMapFour, cancel, mapFieldsFour_fusion]

theorem matrixMap_at (f : BitVec w → BitVec w) (packed : BitVec (rows * (cols * w)))
    (r : Fin rows) (c : Fin cols) :
    unpackFields w cols (unpackFields (cols * w) rows (matrixMap rows cols f packed) r) c =
      f (unpackFields w cols (unpackFields (cols * w) rows packed r) c) := by
  have hr := field_extent r cols
  have bounded : r.val * cols + c.val < rows * cols := by omega
  have h := mapFields_at f
    (BitVec.cast (Nat.mul_assoc rows cols w).symm packed)
    ⟨r.val * cols + c.val, bounded⟩
  simp only [matrixMap, unpackFields_at, BitVec.extractLsb'_cast] at h ⊢
  rw [extract_nested _ _ _ _ _ (field_extent c w),
    extract_nested _ _ _ _ _ (field_extent c w)]
  simpa only [Nat.add_mul, Nat.mul_assoc] using h

theorem matrixMapFour_at (f : LV w → LV w) (packed : LV (rows * (cols * w)))
    (r : Fin rows) (c : Fin cols) :
    LV.extract (c.val * w) w
      (LV.extract (r.val * (cols * w)) (cols * w) (matrixMapFour rows cols f packed)) =
    f (LV.extract (c.val * w) w
      (LV.extract (r.val * (cols * w)) (cols * w) packed)) := by
  have hr := field_extent r cols
  have bounded : r.val * cols + c.val < rows * cols := by omega
  have h := mapFieldsFour_at f
    (LV.cast (Nat.mul_assoc rows cols w).symm packed)
    ⟨r.val * cols + c.val, bounded⟩
  have nested (bits : LV (rows * (cols * w))) :
      LV.extract (c.val * w) w
        (LV.extract (r.val * (cols * w)) (cols * w) bits) =
      LV.extract ((r.val * cols + c.val) * w) w bits := by
    apply LV.ext <;>
      simpa only [LV.extract, Nat.add_mul, Nat.mul_assoc] using
        extract_nested _ _ _ _ _ (field_extent c w)
  rw [nested, nested]
  simpa only [matrixMapFour, LV.extract, LV.cast, BitVec.extractLsb'_cast] using h

theorem matrixFields_ext (a b : BitVec (rows * (cols * w)))
    (fields : ∀ (r : Fin rows) (c : Fin cols),
      unpackFields w cols (unpackFields (cols * w) rows a r) c =
        unpackFields w cols (unpackFields (cols * w) rows b r) c) : a = b := by
  have outer : unpackFields (cols * w) rows a = unpackFields (cols * w) rows b := by
    funext r
    have inner := congrArg (packFields w cols) (funext (fields r))
    simpa only [pack_unpackFields] using inner
  have h := congrArg (packFields (cols * w) rows) outer
  simpa only [pack_unpackFields] using h

theorem matrixMap_transpose (f : BitVec w → BitVec w)
    (packed : BitVec (rows * (cols * w))) :
    transposeFields rows cols (matrixMap rows cols f packed) =
      matrixMap cols rows f (transposeFields rows cols packed) := by
  apply matrixFields_ext
  intro c r
  rw [transposeFields_at, matrixMap_at, matrixMap_at, transposeFields_at]

theorem matrixMapFour_transpose (f : LV w → LV w)
    (packed : LV (rows * (cols * w))) :
    transposeFieldsFour rows cols (matrixMapFour rows cols f packed) =
      matrixMapFour cols rows f (transposeFieldsFour rows cols packed) := by
  have fields (c : Fin cols) (r : Fin rows) :
      LV.extract (r.val * w) w (LV.extract (c.val * (rows * w)) (rows * w)
        (transposeFieldsFour rows cols (matrixMapFour rows cols f packed))) =
      LV.extract (r.val * w) w (LV.extract (c.val * (rows * w)) (rows * w)
        (matrixMapFour cols rows f (transposeFieldsFour rows cols packed))) := by
    rw [transposeFieldsFour_at, matrixMapFour_at, matrixMapFour_at, transposeFieldsFour_at]
  apply LV.ext
  · apply matrixFields_ext
    intro c r
    simpa only [unpackFields_at, LV.extract] using congrArg LV.val (fields c r)
  · apply matrixFields_ext
    intro c r
    simpa only [unpackFields_at, LV.extract] using congrArg LV.inv (fields c r)

theorem matrixIndex_map_selected (f : BitVec w → BitVec w)
    (packed : BitVec (rows * (cols * w))) (row : BitVec kr) (column : BitVec kc)
    (hr : row.toNat < rows) (hc : column.toNat < cols) :
    matrixIndex rows cols (matrixMap rows cols f packed) row column =
      f (matrixIndex rows cols packed row column) := by
  have h := matrixMap_at f packed ⟨row.toNat, hr⟩ ⟨column.toNat, hc⟩
  simpa only [matrixIndex, hr, hc, and_self, ite_true, unpackFields_at,
    extract_nested _ _ _ _ _ (field_extent ⟨column.toNat, hc⟩ w)] using h

theorem matrixIndexFour_map_selected (f : LV w → LV w)
    (packed : LV (rows * (cols * w))) (row : LV kr) (column : LV kc)
    (knownRow : row.known = true) (knownColumn : column.known = true)
    (hr : row.val.toNat < rows) (hc : column.val.toNat < cols) :
    matrixIndexFour rows cols (matrixMapFour rows cols f packed) row column =
      f (matrixIndexFour rows cols packed row column) := by
  rw [matrixIndexFour_selected _ _ _ knownRow knownColumn hr hc,
    matrixIndexFour_selected _ _ _ knownRow knownColumn hr hc]
  have h := matrixMapFour_at f packed ⟨row.val.toNat, hr⟩ ⟨column.val.toNat, hc⟩
  simpa only [LV.extract,
    extract_nested _ _ _ _ _ (field_extent ⟨column.val.toNat, hc⟩ w)] using h

/-- In the zero-abstraction model, an invalid-address rewrite must preserve zero. -/
theorem matrixIndex_map_iff (f : BitVec w → BitVec w)
    (packed : BitVec (rows * (cols * w))) (row : BitVec kr) (column : BitVec kc) :
    matrixIndex rows cols (matrixMap rows cols f packed) row column =
        f (matrixIndex rows cols packed row column) ↔
      (row.toNat < rows ∧ column.toNat < cols) ∨ f 0#w = 0#w := by
  by_cases valid : row.toNat < rows ∧ column.toNat < cols
  · simp [matrixIndex_map_selected f packed row column valid.1 valid.2, valid]
  · simp [matrixIndex, valid, eq_comm]

/-- Known legal addresses allow any kernel; other addresses require preserving all X. -/
theorem matrixIndexFour_map_iff (f : LV w → LV w)
    (packed : LV (rows * (cols * w))) (row : LV kr) (column : LV kc) :
    matrixIndexFour rows cols (matrixMapFour rows cols f packed) row column =
        f (matrixIndexFour rows cols packed row column) ↔
      (row.known = true ∧ column.known = true ∧
        row.val.toNat < rows ∧ column.val.toNat < cols) ∨ f (LV.allX w) = LV.allX w := by
  by_cases valid : row.known = true ∧ column.known = true ∧
      row.val.toNat < rows ∧ column.val.toNat < cols
  · simp [matrixIndexFour_map_selected f packed row column
      valid.1 valid.2.1 valid.2.2.1 valid.2.2.2, valid]
  · simpa [matrixIndexFour, and_assoc, valid] using
      (eq_comm (a := LV.allX w) (b := f (LV.allX w)))

theorem matrixIndex_transpose (packed : BitVec (rows * (cols * w)))
    (row : BitVec kr) (column : BitVec kc) :
    matrixIndex (w := w) cols rows (transposeFields rows cols packed) column row =
      matrixIndex rows cols packed row column := by
  by_cases valid : row.toNat < rows ∧ column.toNat < cols
  · have h := transposeFields_at packed ⟨row.toNat, valid.1⟩ ⟨column.toNat, valid.2⟩
    simpa only [matrixIndex, valid.1, valid.2, and_self, ite_true, unpackFields_at,
      extract_nested _ _ _ _ _ (field_extent ⟨row.toNat, valid.1⟩ w),
      extract_nested _ _ _ _ _ (field_extent ⟨column.toNat, valid.2⟩ w)] using h
  · have swapped : ¬ (column.toNat < cols ∧ row.toNat < rows) := by
      simpa only [and_comm] using valid
    simp [matrixIndex, valid, swapped]

theorem matrixIndexFour_transpose (packed : LV (rows * (cols * w)))
    (row : LV kr) (column : LV kc) :
    matrixIndexFour (w := w) cols rows (transposeFieldsFour rows cols packed) column row =
      matrixIndexFour rows cols packed row column := by
  by_cases valid : row.known = true ∧ column.known = true ∧
      row.val.toNat < rows ∧ column.val.toNat < cols
  · rcases valid with ⟨hkr, hkc, hr, hc⟩
    rw [matrixIndexFour_selected _ _ _ hkc hkr hc hr,
      matrixIndexFour_selected _ _ _ hkr hkc hr hc]
    have h := transposeFieldsFour_at packed ⟨row.val.toNat, hr⟩ ⟨column.val.toNat, hc⟩
    simpa only [LV.extract,
      extract_nested _ _ _ _ _ (field_extent ⟨row.val.toNat, hr⟩ w),
      extract_nested _ _ _ _ _ (field_extent ⟨column.val.toNat, hc⟩ w)] using h
  · have swapped : ¬ (column.known = true ∧ row.known = true ∧
        column.val.toNat < cols ∧ row.val.toNat < rows) :=
      fun ⟨hkc, hkr, hc, hr⟩ => valid ⟨hkr, hkc, hr, hc⟩
    simp [matrixIndexFour, and_assoc, valid, swapped]

end Rohd.Spec
