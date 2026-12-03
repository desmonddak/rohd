-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ArrayIndex.lean
-- Runtime array selection with arbitrary element and index widths.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.Layouts
import Rohd.FourState

namespace Rohd.Spec

/-- Two-state abstraction: invalid selections use zero instead of X. -/
def arrayIndex (count : Nat) (packed : BitVec total) (index : BitVec k) : BitVec w :=
  if index.toNat < count then packed.extractLsb' (index.toNat * w) w else 0#w

/-- Unknown or out-of-range indices yield all X; selected X/Z rails are carried. -/
def arrayIndexFour (count : Nat) (packed : LV total) (index : LV k) : LV w :=
  if index.known && decide (index.val.toNat < count) then
    LV.extract (index.val.toNat * w) w packed
  else LV.allX w

theorem arrayIndex_typed (element : PackedLayout) (count : Nat)
    (packed : BitVec (count * element.width)) (index : BitVec k)
    (bounded : index.toNat < count) :
    element.decode (arrayIndex count packed index) =
      (PackedLayout.array count element).decode packed ⟨index.toNat, bounded⟩ := by
  simp only [arrayIndex, bounded, ite_true]
  exact (PackedLayout.array_at element count packed ⟨index.toNat, bounded⟩).symm

theorem arrayIndex_extent (index : BitVec k) (bounded : index.toNat < count) (w : Nat) :
    index.toNat * w + w ≤ count * w :=
  field_extent ⟨index.toNat, bounded⟩ w

theorem arrayIndexFour_selected (packed : LV total) (index : LV k)
    (known : index.known = true) (bounded : index.val.toNat < count) :
    arrayIndexFour (w := w) count packed index =
      LV.extract (index.val.toNat * w) w packed := by
  simp [arrayIndexFour, known, bounded]

theorem arrayIndexFour_unknown (packed : LV total) (index : LV k)
    (unknown : index.known = false) :
    arrayIndexFour (w := w) count packed index = LV.allX w := by
  simp [arrayIndexFour, unknown]

theorem arrayIndexFour_outside (packed : LV total) (index : LV k)
    (outside : count ≤ index.val.toNat) :
    arrayIndexFour (w := w) count packed index = LV.allX w := by
  simp [arrayIndexFour, show ¬ index.val.toNat < count by omega]

theorem arrayIndexFour_ofBV (packed : BitVec total) (index : BitVec k)
    (bounded : index.toNat < count) :
    arrayIndexFour (w := w) count (LV.ofBV packed) (LV.ofBV index) =
      LV.ofBV (arrayIndex count packed index) := by
  simp [arrayIndexFour, arrayIndex, bounded, LV.known, LV.ofBV, LV.extract]

/-- Separate axis bounds prevent invalid columns from aliasing later rows.
Offsets are natural numbers, with no machine-width intermediate arithmetic. -/
def matrixIndex (rows cols : Nat) (packed : BitVec total)
    (row : BitVec kr) (column : BitVec kc) : BitVec w :=
  if row.toNat < rows ∧ column.toNat < cols then
    packed.extractLsb' (row.toNat * (cols * w) + column.toNat * w) w
  else 0#w

def matrixIndexFour (rows cols : Nat) (packed : LV total)
    (row : LV kr) (column : LV kc) : LV w :=
  if row.known && column.known &&
      decide (row.val.toNat < rows ∧ column.val.toNat < cols) then
    LV.extract (row.val.toNat * (cols * w) + column.val.toNat * w) w packed
  else LV.allX w

theorem matrixIndex_typed (element : PackedLayout) (rows cols : Nat)
    (packed : BitVec (rows * (cols * element.width)))
    (row : BitVec kr) (column : BitVec kc)
    (hr : row.toNat < rows) (hc : column.toNat < cols) :
    element.decode (matrixIndex rows cols packed row column) =
      (PackedLayout.array rows (.array cols element)).decode packed
        ⟨row.toNat, hr⟩ ⟨column.toNat, hc⟩ := by
  simp only [matrixIndex, hr, hc, and_self, ite_true]
  exact (PackedLayout.matrix_at element rows cols packed
    ⟨row.toNat, hr⟩ ⟨column.toNat, hc⟩).symm

/-- Flattening is correct only after checking both coordinates independently. -/
theorem matrixIndex_flatten (packed : BitVec total) (row : BitVec kr) (column : BitVec kc)
    (hr : row.toNat < rows) (hc : column.toNat < cols) :
    matrixIndex (w := w) rows cols packed row column =
      packed.extractLsb' ((row.toNat * cols + column.toNat) * w) w := by
  simp [matrixIndex, hr, hc, Nat.add_mul, Nat.mul_assoc]

theorem matrixIndexFour_selected (packed : LV total) (row : LV kr) (column : LV kc)
    (knownRow : row.known = true) (knownColumn : column.known = true)
    (hr : row.val.toNat < rows) (hc : column.val.toNat < cols) :
    matrixIndexFour (w := w) rows cols packed row column =
      LV.extract (row.val.toNat * (cols * w) + column.val.toNat * w) w packed := by
  simp [matrixIndexFour, knownRow, knownColumn, hr, hc]

theorem matrixIndexFour_invalid (packed : LV total) (row : LV kr) (column : LV kc)
    (invalid : row.known = false ∨ column.known = false ∨
      rows ≤ row.val.toNat ∨ cols ≤ column.val.toNat) :
    matrixIndexFour (w := w) rows cols packed row column = LV.allX w := by
  rcases invalid with h | h | h | h
  · simp [matrixIndexFour, h]
  · simp [matrixIndexFour, h]
  · simp [matrixIndexFour, show ¬ row.val.toNat < rows by omega]
  · simp [matrixIndexFour, show ¬ column.val.toNat < cols by omega]

theorem matrixIndexFour_ofBV (packed : BitVec total) (row : BitVec kr) (column : BitVec kc)
    (hr : row.toNat < rows) (hc : column.toNat < cols) :
    matrixIndexFour (w := w) rows cols (LV.ofBV packed) (LV.ofBV row) (LV.ofBV column) =
      LV.ofBV (matrixIndex rows cols packed row column) := by
  simp [matrixIndexFour, matrixIndex, hr, hc, LV.known, LV.ofBV, LV.extract]

namespace ArrayAxes

/-- Coordinates are natural numbers converted losslessly from each axis bus. -/
structure Axis where
  size : Nat
  index : Nat
  known : Bool

def count : List Axis → Nat
  | [] => 1
  | axis :: rest => axis.size * count rest

def offset : List Axis → Nat
  | [] => 0
  | axis :: rest => axis.index * count rest + offset rest

def Bounded (axes : List Axis) : Prop := ∀ axis ∈ axes, axis.index < axis.size

def Safe (axes : List Axis) : Prop :=
  ∀ axis ∈ axes, axis.known = true ∧ axis.index < axis.size

instance (axes : List Axis) : Decidable (Bounded axes) := inferInstanceAs
  (Decidable (∀ axis ∈ axes, axis.index < axis.size))

instance (axes : List Axis) : Decidable (Safe axes) := inferInstanceAs
  (Decidable (∀ axis ∈ axes, axis.known = true ∧ axis.index < axis.size))

theorem offset_lt (axes : List Axis) (bounded : Bounded axes) :
    offset axes < count axes := by
  induction axes with
  | nil => simp [offset, count]
  | cons axis rest ih =>
    have head := bounded axis (by simp)
    have tail := ih (fun a ha => bounded a (by simp [ha]))
    have bound := Nat.mul_le_mul_right (count rest) (Nat.succ_le_of_lt head)
    simp only [offset, count]
    rw [Nat.succ_mul] at bound
    omega

theorem extent (axes : List Axis) (bounded : Bounded axes) (w : Nat) :
    offset axes * w + w ≤ count axes * w :=
  field_extent ⟨offset axes, offset_lt axes bounded⟩ w

theorem safe_bounded (axes : List Axis) (safe : Safe axes) : Bounded axes :=
  fun axis h => (safe axis h).2

theorem exceptional_iff (axes : List Axis) :
    ¬ Safe axes ↔ ∃ axis ∈ axes, axis.known = false ∨ axis.size ≤ axis.index := by
  classical
  constructor
  · intro notSafe
    apply Classical.byContradiction
    intro none
    apply notSafe
    intro axis member
    have good : ¬ (axis.known = false ∨ axis.size ≤ axis.index) :=
      fun bad => none ⟨axis, member, bad⟩
    constructor
    · cases hk : axis.known
      · exact False.elim (good (Or.inl hk))
      · rfl
    · by_cases bounded : axis.index < axis.size
      · exact bounded
      · exact False.elim (good (Or.inr (by omega)))
  · rintro ⟨axis, member, bad⟩ safe
    rcases safe axis member with ⟨known, bounded⟩
    rcases bad with h | h
    · simp [h] at known
    · omega

end ArrayAxes

/-- Arbitrary-rank, independently bounded, row-major runtime selection. -/
def axesIndex (axes : List ArrayAxes.Axis) (packed : BitVec total) : BitVec w :=
  if ArrayAxes.Bounded axes then packed.extractLsb' (ArrayAxes.offset axes * w) w else 0#w

def axesIndexFour (axes : List ArrayAxes.Axis) (packed : LV total) : LV w :=
  if ArrayAxes.Safe axes then LV.extract (ArrayAxes.offset axes * w) w packed else LV.allX w

theorem axesIndex_typed (element : PackedLayout) (axes : List ArrayAxes.Axis)
    (packed : BitVec (ArrayAxes.count axes * element.width))
    (bounded : ArrayAxes.Bounded axes) :
    element.decode (axesIndex axes packed) =
      (PackedLayout.array (ArrayAxes.count axes) element).decode packed
        ⟨ArrayAxes.offset axes, ArrayAxes.offset_lt axes bounded⟩ := by
  simp only [axesIndex, bounded, ite_true]
  exact (PackedLayout.array_at element _ packed
    ⟨ArrayAxes.offset axes, ArrayAxes.offset_lt axes bounded⟩).symm

theorem axesIndexFour_selected (axes : List ArrayAxes.Axis) (packed : LV total)
    (safe : ArrayAxes.Safe axes) :
    axesIndexFour (w := w) axes packed = LV.extract (ArrayAxes.offset axes * w) w packed := by
  simp [axesIndexFour, safe]

theorem axesIndexFour_invalid (axes : List ArrayAxes.Axis) (packed : LV total)
    (invalid : ∃ axis ∈ axes, axis.known = false ∨ axis.size ≤ axis.index) :
    axesIndexFour (w := w) axes packed = LV.allX w := by
  simp [axesIndexFour, (ArrayAxes.exceptional_iff axes).mpr invalid]

theorem axesIndexFour_ofBV (axes : List ArrayAxes.Axis) (packed : BitVec total)
    (safe : ArrayAxes.Safe axes) :
    axesIndexFour (w := w) axes (LV.ofBV packed) = LV.ofBV (axesIndex axes packed) := by
  simp [axesIndexFour, axesIndex, safe, ArrayAxes.safe_bounded axes safe, LV.extract, LV.ofBV]

theorem axesIndex_matrix (packed : BitVec total) (row : BitVec kr) (column : BitVec kc) :
    axesIndex (w := w) [⟨rows, row.toNat, true⟩, ⟨cols, column.toNat, true⟩] packed =
      matrixIndex rows cols packed row column := by
  simp [axesIndex, ArrayAxes.Bounded, ArrayAxes.offset, ArrayAxes.count,
    matrixIndex, Nat.add_mul, Nat.mul_assoc]

theorem axesIndexFour_matrix (packed : LV total) (row : LV kr) (column : LV kc) :
    axesIndexFour (w := w)
        [⟨rows, row.val.toNat, row.known⟩, ⟨cols, column.val.toNat, column.known⟩] packed =
      matrixIndexFour rows cols packed row column := by
  simp [axesIndexFour, ArrayAxes.Safe, ArrayAxes.offset, ArrayAxes.count,
    matrixIndexFour, Bool.and_eq_true, and_assoc, and_left_comm, and_comm,
    Nat.add_mul, Nat.mul_assoc]

end Rohd.Spec
