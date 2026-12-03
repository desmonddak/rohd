-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ArrayMap.lean
-- Count-independent homogeneous element transformations.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.Layouts
import Rohd.FourState

namespace Rohd.Spec

def mapFields (count : Nat) (f : BitVec w → BitVec w)
    (packed : BitVec (count * w)) : BitVec (count * w) :=
  packFields w count (fun i => f (unpackFields w count packed i))

theorem mapFields_at (f : BitVec w → BitVec w) (packed : BitVec (count * w)) (i : Fin count) :
    unpackFields w count (mapFields count f packed) i =
      f (unpackFields w count packed i) := by
  simp only [mapFields, unpack_packFields]

theorem mapFields_fusion (f g : BitVec w → BitVec w) (packed : BitVec (count * w)) :
    mapFields count g (mapFields count f packed) =
      mapFields count (fun element => g (f element)) packed := by
  simp only [mapFields, unpack_packFields]

theorem mapFields_typed (element : PackedLayout)
    (f : BitVec element.width → BitVec element.width) (g : element.Value → element.Value)
    (refines : ∀ bits, element.decode (f bits) = g (element.decode bits))
    (packed : BitVec (count * element.width)) (i : Fin count) :
    (PackedLayout.array count element).decode (mapFields count f packed) i =
      g ((PackedLayout.array count element).decode packed i) := by
  simp only [PackedLayout.decode, mapFields_at, refines]

def mapFieldsFour (count : Nat) (f : LV w → LV w)
    (packed : LV (count * w)) : LV (count * w) :=
  let fields := fun i => f ⟨unpackFields w count packed.val i, unpackFields w count packed.inv i⟩
  ⟨packFields w count (fun i => (fields i).val),
    packFields w count (fun i => (fields i).inv)⟩

theorem mapFieldsFour_at (f : LV w → LV w) (packed : LV (count * w)) (i : Fin count) :
    LV.extract (i.val * w) w (mapFieldsFour count f packed) =
      f (LV.extract (i.val * w) w packed) := by
  have hv := congrFun (unpack_packFields w count
    (fun j => (f ⟨unpackFields w count packed.val j, unpackFields w count packed.inv j⟩).val)) i
  have hi := congrFun (unpack_packFields w count
    (fun j => (f ⟨unpackFields w count packed.val j, unpackFields w count packed.inv j⟩).inv)) i
  apply LV.ext
  · simpa only [mapFieldsFour, LV.extract, unpackFields_at] using hv
  · simpa only [mapFieldsFour, LV.extract, unpackFields_at] using hi

theorem mapFieldsFour_fusion (f g : LV w → LV w) (packed : LV (count * w)) :
    mapFieldsFour count g (mapFieldsFour count f packed) =
      mapFieldsFour count (fun element => g (f element)) packed := by
  simp only [mapFieldsFour, unpack_packFields]

theorem extract_field_allX (i : Fin count) :
    LV.extract (i.val * w) w (LV.allX (count * w)) = LV.allX w := by
  apply LV.ext
  · simp [LV.extract, LV.allX]
  · simpa only [LV.extract, LV.allX] using
      extract_allOnes _ _ _ (field_extent i w)

theorem mapFieldsFour_allX (f : LV w → LV w) (strict : f (LV.allX w) = LV.allX w) :
    mapFieldsFour count f (LV.allX (count * w)) = LV.allX (count * w) := by
  have fields (i : Fin count) :
      LV.extract (i.val * w) w (mapFieldsFour count f (LV.allX (count * w))) =
        LV.extract (i.val * w) w (LV.allX (count * w)) := by
    rw [mapFieldsFour_at, extract_field_allX, strict]
  apply LV.ext
  · have values : unpackFields w count (mapFieldsFour count f (LV.allX (count * w))).val =
        unpackFields w count (LV.allX (count * w)).val := by
      funext i
      simpa only [unpackFields_at, LV.extract] using congrArg LV.val (fields i)
    simpa only [pack_unpackFields] using congrArg (packFields w count) values
  · have invalids : unpackFields w count (mapFieldsFour count f (LV.allX (count * w))).inv =
        unpackFields w count (LV.allX (count * w)).inv := by
      funext i
      simpa only [unpackFields_at, LV.extract] using congrArg LV.inv (fields i)
    simpa only [pack_unpackFields] using congrArg (packFields w count) invalids

theorem mapFieldsFour_allX_iff (positive : 0 < count) (f : LV w → LV w) :
    mapFieldsFour count f (LV.allX (count * w)) = LV.allX (count * w) ↔
      f (LV.allX w) = LV.allX w := by
  constructor
  · intro h
    have selected := mapFieldsFour_at f (LV.allX (count * w)) ⟨0, positive⟩
    rw [h, extract_field_allX] at selected
    exact selected.symm
  · exact mapFieldsFour_allX f

end Rohd.Spec
