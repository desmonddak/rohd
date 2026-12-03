-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ArrayPermutation.lean
-- Count-independent checked element permutations and dual-rail placement.
--
-- 2026 December 3
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.ArrayMap

namespace Rohd.Spec

structure ArrayPermutation (count : Nat) where
  forward : Fin count → Fin count
  backward : Fin count → Fin count
  backward_forward : ∀ i, backward (forward i) = i
  forward_backward : ∀ i, forward (backward i) = i

namespace ArrayPermutation

/-- Destination-to-source indices and their inverse must be bounded and
mutually inverse throughout the domain, not merely at an elaboration seed. -/
def Laws (count : Nat) (forward backward : Nat → Nat) : Prop :=
  ∀ i, i < count →
    forward i < count ∧ backward i < count ∧
      backward (forward i) = i ∧ forward (backward i) = i

def ofNat (count : Nat) (forward backward : Nat → Nat)
    (laws : Laws count forward backward) : ArrayPermutation count where
  forward i := ⟨forward i.val, (laws i.val i.isLt).1⟩
  backward i := ⟨backward i.val, (laws i.val i.isLt).2.1⟩
  backward_forward i := Fin.ext (laws i.val i.isLt).2.2.1
  forward_backward i := Fin.ext (laws i.val i.isLt).2.2.2

def inverse (p : ArrayPermutation count) : ArrayPermutation count :=
  ⟨p.backward, p.forward, p.forward_backward, p.backward_forward⟩

theorem reverse_laws (count : Nat) :
    Laws count (fun i => count - 1 - i) (fun i => count - 1 - i) := by
  intro i hi
  dsimp
  omega

theorem rotate_laws (count : Nat) :
    Laws count (fun i => if i + 1 < count then i + 1 else 0)
      (fun i => if i = 0 then count - 1 else i - 1) := by
  intro i hi
  dsimp
  repeat' first | apply And.intro | split
  all_goals omega

end ArrayPermutation

def permuteFields (p : ArrayPermutation count) (packed : BitVec (count * w)) :
    BitVec (count * w) :=
  packFields w count (fun i => unpackFields w count packed (p.forward i))

theorem permuteFields_at (p : ArrayPermutation count)
    (packed : BitVec (count * w)) (i : Fin count) :
    unpackFields w count (permuteFields p packed) i =
      unpackFields w count packed (p.forward i) := by
  simp only [permuteFields, unpack_packFields]

theorem permuteFields_inverse (p : ArrayPermutation count) (packed : BitVec (count * w)) :
    permuteFields p.inverse (permuteFields p packed) = packed := by
  simp only [permuteFields, unpack_packFields, ArrayPermutation.inverse,
    p.forward_backward, pack_unpackFields]

theorem permuteFields_typed (element : PackedLayout) (p : ArrayPermutation count)
    (packed : BitVec (count * element.width)) (i : Fin count) :
    (PackedLayout.array count element).decode (permuteFields p packed) i =
      (PackedLayout.array count element).decode packed (p.forward i) := by
  simp only [PackedLayout.decode, permuteFields_at]

def permuteFieldsFour (p : ArrayPermutation count) (packed : LV (count * w)) :
    LV (count * w) :=
  ⟨permuteFields p packed.val, permuteFields p packed.inv⟩

theorem permuteFieldsFour_at (p : ArrayPermutation count)
    (packed : LV (count * w)) (i : Fin count) :
    LV.extract (i.val * w) w (permuteFieldsFour p packed) =
      LV.extract ((p.forward i).val * w) w packed := by
  apply LV.ext <;>
    simp only [permuteFieldsFour, LV.extract, ← unpackFields_at, permuteFields_at]

theorem permuteFieldsFour_inverse (p : ArrayPermutation count) (packed : LV (count * w)) :
    permuteFieldsFour p.inverse (permuteFieldsFour p packed) = packed := by
  apply LV.ext <;> simp only [permuteFieldsFour, permuteFields_inverse]

theorem permuteFieldsFour_allX (p : ArrayPermutation count) :
    permuteFieldsFour p (LV.allX (count * w)) = LV.allX (count * w) := by
  have fields (i : Fin count) :
      LV.extract (i.val * w) w (permuteFieldsFour p (LV.allX (count * w))) =
        LV.extract (i.val * w) w (LV.allX (count * w)) := by
    rw [permuteFieldsFour_at, extract_field_allX, extract_field_allX]
  apply LV.ext
  · have h := funext (fun i => congrArg LV.val (fields i))
    simpa only [LV.extract, ← unpackFields_at, pack_unpackFields] using
      congrArg (packFields w count) h
  · have h := funext (fun i => congrArg LV.inv (fields i))
    simpa only [LV.extract, ← unpackFields_at, pack_unpackFields] using
      congrArg (packFields w count) h

end Rohd.Spec
