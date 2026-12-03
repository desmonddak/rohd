-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ArrayTranspose.lean
-- Symbolic matrix permutations preserving every payload bit and rail.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.Layouts
import Rohd.FourState

namespace Rohd.Spec

def transposeFields (rows cols : Nat) (packed : BitVec (rows * (cols * w))) :
    BitVec (cols * (rows * w)) :=
  packFields (rows * w) cols (fun c =>
    packFields w rows (fun r =>
      unpackFields w cols (unpackFields (cols * w) rows packed r) c))

theorem transposeFields_at (packed : BitVec (rows * (cols * w)))
    (r : Fin rows) (c : Fin cols) :
    unpackFields w rows (unpackFields (rows * w) cols
      (transposeFields rows cols packed) c) r =
        unpackFields w cols (unpackFields (cols * w) rows packed r) c := by
  simp only [transposeFields, unpack_packFields]

theorem transposeFields_involutive (packed : BitVec (rows * (cols * w))) :
    transposeFields cols rows (transposeFields rows cols packed) = packed := by
  simp only [transposeFields, unpack_packFields, pack_unpackFields]

theorem transposeFields_typed (element : PackedLayout)
    (packed : BitVec (rows * (cols * element.width))) (r : Fin rows) (c : Fin cols) :
    (PackedLayout.array cols (.array rows element)).decode
      (transposeFields rows cols packed) c r =
        (PackedLayout.array rows (.array cols element)).decode packed r c := by
  simp only [PackedLayout.decode, PackedLayout.width, transposeFields_at]

def transposeFieldsFour (rows cols : Nat) (packed : LV (rows * (cols * w))) :
    LV (cols * (rows * w)) :=
  ⟨transposeFields rows cols packed.val, transposeFields rows cols packed.inv⟩

theorem transposeFieldsFour_involutive (packed : LV (rows * (cols * w))) :
    transposeFieldsFour cols rows (transposeFieldsFour rows cols packed) = packed := by
  apply LV.ext <;> simp only [transposeFieldsFour, transposeFields_involutive]

theorem transposeFieldsFour_at (packed : LV (rows * (cols * w)))
    (r : Fin rows) (c : Fin cols) :
    LV.extract (r.val * w) w
      (LV.extract (c.val * (rows * w)) (rows * w) (transposeFieldsFour rows cols packed)) =
    LV.extract (c.val * w) w
      (LV.extract (r.val * (cols * w)) (cols * w) packed) := by
  apply LV.ext
  · simpa only [LV.extract, transposeFieldsFour, unpackFields_at] using
      transposeFields_at packed.val r c
  · simpa only [LV.extract, transposeFieldsFour, unpackFields_at] using
      transposeFields_at packed.inv r c

end Rohd.Spec
