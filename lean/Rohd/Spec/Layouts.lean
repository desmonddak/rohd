-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Layouts.lean
-- Parameter-dependent typed fields, repeated schemas, and packed codecs.
--
-- 2026 December 2
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.Sequential

namespace Rohd.Spec

/-- Array element zero occupies the least-significant packed bits, matching
ROHD structure element order. Empty arrays have a unique zero-width encoding. -/
def packFields (w : Nat) : (n : Nat) → (Fin n → BitVec w) → BitVec (n * w)
  | 0, _ => 0#(0 * w)
  | n + 1, values =>
    BitVec.cast (by simp [Nat.succ_mul])
      (packFields w n (fun i => values i.succ) ++ values 0)

def unpackFields (w : Nat) : (n : Nat) → BitVec (n * w) → Fin n → BitVec w
  | 0, _, i => Fin.elim0 i
  | n + 1, bits, i => Fin.cases (BitVec.extractLsb' 0 w bits)
      (unpackFields w n (BitVec.extractLsb' w (n * w) bits)) i

theorem unpack_packFields (w n : Nat) (values : Fin n → BitVec w) :
    unpackFields w n (packFields w n values) = values := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpackFields, packFields, BitVec.extractLsb'_cast,
        BitVec.extractLsb'_append_eq_right]
    · simpa [unpackFields, packFields, BitVec.extractLsb'_cast,
        BitVec.extractLsb'_append_eq_left] using congrFun (ih (fun j => values j.succ)) j

theorem pack_unpackFields (w n : Nat) (bits : BitVec (n * w)) :
    packFields w n (unpackFields w n bits) = bits := by
  induction n with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    omega
  | succ n ih =>
    simp only [packFields, unpackFields, Fin.cases_zero, Fin.cases_succ, ih]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split
    · simp_all
    · have htail : i - w < n * w := by
        rw [Nat.add_mul, Nat.one_mul] at hi
        omega
      simp_all [show w + (i - w) = i by omega]

theorem field_extent (i : Fin n) (w : Nat) :
    i.val * w + w ≤ n * w := by
  have h := Nat.mul_le_mul_right w i.isLt
  simpa only [Nat.succ_mul] using h

theorem matrix_extent (r : Fin rows) (c : Fin cols) (w : Nat) :
    r.val * (cols * w) + c.val * w + w ≤ rows * (cols * w) := by
  have hr := field_extent r (cols * w)
  have hc := field_extent c w
  omega

/-- Every field offset is derived from its symbolic index, not its elaboration
position in a seed-sized list. The `Fin` bound prevents out-of-range fields. -/
theorem unpackFields_at (w n : Nat) (bits : BitVec (n * w)) (i : Fin n) :
    unpackFields w n bits i = BitVec.extractLsb' (i.val * w) w bits := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpackFields]
    · simp only [unpackFields, Fin.cases_succ, ih, Fin.val_succ]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have extent := field_extent j w
      have bound : j.val * w + k < n * w := by omega
      simp [BitVec.getLsbD_extractLsb', hk, Nat.add_mul, Nat.add_comm, Nat.add_left_comm]
      omega

/-- Bounded nested slices compose without truncation or zero-filled padding. -/
theorem extract_nested (bits : BitVec w) (outer outerWidth inner len : Nat)
    (bounded : inner + len ≤ outerWidth) :
    BitVec.extractLsb' inner len (BitVec.extractLsb' outer outerWidth bits) =
      BitVec.extractLsb' (outer + inner) len bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have bound : inner + i < outerWidth := by omega
  simp [hi, bound, Nat.add_assoc]

theorem extract_allOnes (start len total : Nat) (bounded : start + len ≤ total) :
    BitVec.extractLsb' start len (BitVec.allOnes total) = BitVec.allOnes len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have inside : start + i < total := by omega
  simp [hi, inside]

/-- Schemas may contain parameter-dependent field counts and arbitrarily
nested array dimensions. Pair fields are ordered from low to high bits. -/
inductive PackedLayout where
  | bits (width : Nat)
  | pair (low high : PackedLayout)
  | array (count : Nat) (element : PackedLayout)

namespace PackedLayout

def width : PackedLayout → Nat
  | .bits w => w
  | .pair low high => high.width + low.width
  | .array count element => count * element.width

def Value : PackedLayout → Type
  | .bits w => BitVec w
  | .pair low high => low.Value × high.Value
  | .array count element => Fin count → element.Value

def encode : (layout : PackedLayout) → layout.Value → BitVec layout.width
  | .bits _, value => value
  | .pair low high, value => high.encode value.2 ++ low.encode value.1
  | .array count element, value => packFields element.width count (fun i => element.encode (value i))

def decode : (layout : PackedLayout) → BitVec layout.width → layout.Value
  | .bits _, packed => packed
  | .pair low high, packed =>
    (low.decode (BitVec.extractLsb' 0 low.width packed),
      high.decode (BitVec.extractLsb' low.width high.width packed))
  | .array count element, packed => fun i =>
    element.decode (unpackFields element.width count packed i)

theorem decode_encode (layout : PackedLayout) (value : layout.Value) :
    layout.decode (layout.encode value) = value := by
  induction layout with
  | bits => rfl
  | pair low high ihLow ihHigh =>
    rcases value with ⟨a, b⟩
    change (low.decode ((high.encode b ++ low.encode a).extractLsb' 0 low.width),
      high.decode ((high.encode b ++ low.encode a).extractLsb' low.width high.width)) = (a, b)
    simp only [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left, ihLow, ihHigh]
  | array count element ih =>
    simp only [encode, decode, unpack_packFields]
    funext i
    exact ih (value i)

theorem encode_decode (layout : PackedLayout) (bits : BitVec layout.width) :
    layout.encode (layout.decode bits) = bits := by
  induction layout with
  | bits => rfl
  | pair low high ihLow ihHigh =>
    simp only [decode, encode, ihLow, ihHigh]
    exact BitVec.extractLsb'_append_extractLsb'
  | array count element ih =>
    simp only [decode, encode, ih]
    exact pack_unpackFields element.width count bits

/-- Packed equality is equivalent to equality of every typed field, including
all entries of parameter-dependent arrays. -/
theorem encode_injective (layout : PackedLayout) (a b : layout.Value) :
    layout.encode a = layout.encode b ↔ a = b := by
  constructor
  · intro h
    simpa only [decode_encode] using congrArg layout.decode h
  · intro h; rw [h]

def zero (layout : PackedLayout) : layout.Value := layout.decode 0#layout.width

theorem array_at (element : PackedLayout) (count : Nat)
    (packed : BitVec (array count element).width) (i : Fin count) :
    (array count element).decode packed i =
      element.decode (BitVec.extractLsb' (i.val * element.width) element.width packed) := by
  exact congrArg element.decode (unpackFields_at element.width count packed i)

theorem array_zero (element : PackedLayout) (count : Nat) (i : Fin count) :
    (array count element).zero i = element.zero := by
  simp only [zero, array_at, BitVec.extractLsb'_zero]

/-- A two-dimensional array's index interactions determine the exact flattened
offset, while its element schema may itself contain nested structures. -/
theorem matrix_at (element : PackedLayout) (rows cols : Nat)
    (packed : BitVec (array rows (array cols element)).width) (r : Fin rows) (c : Fin cols) :
    (array rows (array cols element)).decode packed r c =
      element.decode (BitVec.extractLsb'
        (r.val * (cols * element.width) + c.val * element.width) element.width packed) := by
  rw [array_at, array_at]
  exact congrArg element.decode (extract_nested packed _ _ _ _ (field_extent c element.width))

def muxValue (layout : PackedLayout) (select : Bool) (a b : layout.Value) : layout.Value :=
  if select then b else a

theorem mux_refines (layout : PackedLayout) (select : Bool) (a b : layout.Value) :
    layout.decode (if select then layout.encode b else layout.encode a) =
      layout.muxValue select a b := by
  cases select <;> simp [muxValue, decode_encode]

/-- Typed register reset values need not be zero or field-uniform. -/
def registerNext (layout : PackedLayout) (state input resetValue : layout.Value)
    (enable reset : Bool) : layout.Value :=
  if reset then resetValue else if enable then input else state

theorem register_refines (layout : PackedLayout) (state input resetValue : layout.Value)
    (enable reset : Bool) :
    layout.decode (if reset then layout.encode resetValue
      else if enable then layout.encode input else layout.encode state) =
      layout.registerNext state input resetValue enable reset := by
  cases reset <;> cases enable <;> simp [registerNext, decode_encode]

theorem register_run_refines (layout : PackedLayout) (state resetValue : layout.Value)
    (inputs : List (layout.Value × Bool × Bool)) :
    layout.decode
      (inputs.foldl (fun state i => if i.2.2 then layout.encode resetValue
        else if i.2.1 then layout.encode i.1 else state) (layout.encode state)) =
    inputs.foldl (fun state i => layout.registerNext state i.1 resetValue i.2.1 i.2.2) state := by
  induction inputs generalizing state with
  | nil => exact layout.decode_encode state
  | cons i rest ih =>
    simp only [List.foldl_cons]
    cases hr : i.2.2 <;> cases he : i.2.1 <;>
      simpa [registerNext, hr, he] using ih (layout.registerNext state i.1 resetValue i.2.1 i.2.2)

end PackedLayout

end Rohd.Spec
