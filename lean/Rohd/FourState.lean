-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- FourState.lean
-- Four-state (0, 1, X, Z) vectors and the SystemVerilog rules for
-- operating on them, used by four-state generated ROHD Lean models.
--
-- 2026 November 25
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Prelude

namespace Rohd

/-- A vector of four-state bits, in the encoding ROHD's `LogicValue` uses:
bit `i` is `0` or `1` (its `val` bit) when its `inv` bit is clear, and is `X`
(`val` clear) or `Z` (`val` set) when its `inv` bit is set. Every pair of
vectors is therefore a value, and equality is four-state identity (`===`). -/
@[ext] structure LV (w : Nat) where
  val : BitVec w
  inv : BitVec w
  deriving DecidableEq, Repr

namespace LV

variable {w m n : Nat}

/-- A fully known vector. -/
def ofBV (a : BitVec w) : LV w := ⟨a, 0#w⟩

/-- Width equality transports both rails without resizing or losing X/Z. -/
def cast (h : w = m) (a : LV w) : LV m :=
  ⟨a.val.cast h, a.inv.cast h⟩

@[simp] theorem cast_self (a : LV w) (h : w = w) : cast h a = a := by
  cases a
  rfl

@[simp] theorem cast_val (h : w = m) (a : LV w) : (cast h a).val = a.val.cast h := rfl
@[simp] theorem cast_inv (h : w = m) (a : LV w) : (cast h a).inv = a.inv.cast h := rfl

/-- The vector whose every bit is `X`. -/
def allX (w : Nat) : LV w := ⟨0#w, BitVec.allOnes w⟩

/-- Whether every bit is `0` or `1`. -/
def known (a : LV w) : Bool := a.inv == 0#w

/-- Whether a condition is true: a known `1`. An `if` whose condition is
`X` or `Z` takes its else branch, and a register whose enable or reset is
`X` or `Z` behaves as if it were `0`. -/
def isTrue (c : LV 1) : Bool := c.val == 1#1 && c.inv == 0#1

/-- Four-state identity (`===`): every bit is in the same state. A `case`
item is selected this way. -/
def same (a b : LV w) : Bool := a.val == b.val && a.inv == b.inv

/-- SystemVerilog edges: 0→X/Z and X/Z→1 are rising edges; the dual
transitions are falling edges. X↔Z is neither. -/
def edge (rising : Bool) (before after : LV 1) : Bool :=
  let origin := if rising then same before (ofBV 0#1) else isTrue before
  let dest := if rising then isTrue after else same after (ofBV 0#1)
  (origin && (dest || !after.known)) || (!before.known && dest)

theorem edge_known (rising : Bool) (before after : BitVec 1) :
    edge rising (ofBV before) (ofBV after) =
      if rising then before == 0#1 && after == 1#1
      else before == 1#1 && after == 0#1 := by
  cases rising <;> simp [edge, same, isTrue, known, ofBV]

@[simp] theorem edge_self (rising : Bool) (a : LV 1) :
    edge rising a a = false := by
  by_cases hi : a.inv = 0#1 <;> by_cases hv : a.val = 0#1 <;>
    cases rising <;> simp [edge, same, isTrue, known, ofBV, hi, hv]

/-- One of two vectors. Selection is made on each of the two bit vectors,
so that it needs no decision procedure and stays within what `bv_decide`
understands once the operators are unfolded. -/
def ite (c : Bool) (a b : LV w) : LV w :=
  ⟨bif c then a.val else b.val, bif c then a.inv else b.inv⟩

/-- The result of an operator that yields `X` in every bit unless `k`
holds: arithmetic, relational comparison, XOR reduction. -/
def guard (k : Bool) (r : BitVec w) : LV w := ite k (ofBV r) (allX w)

/-! ### Bitwise operators: each result bit follows the three-valued table
for its operand bits, with `Z` read as `X`. -/

def not (a : LV w) : LV w := ⟨~~~a.val &&& ~~~a.inv, a.inv⟩

def and (a b : LV w) : LV w :=
  let unknown := a.inv ||| b.inv
  let zero := (~~~a.val &&& ~~~a.inv) ||| (~~~b.val &&& ~~~b.inv)
  ⟨~~~unknown &&& ~~~zero, unknown &&& ~~~zero⟩

def or (a b : LV w) : LV w :=
  let unknown := a.inv ||| b.inv
  let one := (a.val &&& ~~~a.inv) ||| (b.val &&& ~~~b.inv)
  ⟨one, unknown &&& ~~~one⟩

def xor (a b : LV w) : LV w :=
  let unknown := a.inv ||| b.inv
  ⟨(a.val ^^^ b.val) &&& ~~~unknown, unknown⟩

/-! ### Reductions -/

/-- AND reduction: `0` if any bit is `0`, otherwise `X` if any is unknown. -/
def andR (a : LV w) : LV 1 :=
  ite (~~~a.val &&& ~~~a.inv != 0#w) (ofBV 0#1) (guard a.known 1#1)

/-- OR reduction: `1` if any bit is `1`, otherwise `X` if any is unknown. -/
def orR (a : LV w) : LV 1 :=
  ite (a.val &&& ~~~a.inv != 0#w) (ofBV 1#1) (guard a.known 0#1)

/-! ### Equality: `X` only when the known bits do not settle it. -/

def eq (a b : LV w) : LV 1 :=
  ite ((a.val ^^^ b.val) &&& ~~~(a.inv ||| b.inv) != 0#w) (ofBV 0#1)
    (guard (a.known && b.known) 1#1)

def ne (a b : LV w) : LV 1 := not (eq a b)

/-! ### Shifts: bits move with their state; an unknown amount gives `X`.
An arithmetic right shift fills with the sign bit whatever its state. -/

def shlN (a : LV w) (k : Nat) : LV w := ⟨a.val <<< k, a.inv <<< k⟩
def shrN (a : LV w) (k : Nat) : LV w := ⟨a.val >>> k, a.inv >>> k⟩
def sarN (a : LV w) (k : Nat) : LV w :=
  ⟨a.val.sshiftRight k, a.inv.sshiftRight k⟩

def shl (a : LV w) (s : LV m) : LV w :=
  ite s.known ⟨Rohd.shl a.val s.val, Rohd.shl a.inv s.val⟩ (allX w)
def shr (a : LV w) (s : LV m) : LV w :=
  ite s.known ⟨Rohd.shr a.val s.val, Rohd.shr a.inv s.val⟩ (allX w)
def sar (a : LV w) (s : LV m) : LV w :=
  ite s.known ⟨Rohd.sar a.val s.val, Rohd.sar a.inv s.val⟩ (allX w)

/-! ### Selection -/

/-- The conditional operator. With an unknown condition the result keeps
the bits on which both alternatives are the same known value. -/
def mux (c : LV 1) (d1 d0 : LV w) : LV w :=
  let same := ~~~(d1.val ^^^ d0.val) &&& ~~~(d1.inv ||| d0.inv)
  ite c.known (ite (c.val == 1#1) d1 d0) ⟨d1.val &&& same, ~~~same⟩

/-- Bit `i` of `a`; `X` when the index is unknown or out of range. -/
def index (a : LV w) (i : LV m) : LV 1 :=
  ite (i.known && decide (i.val.toNat < w))
    ⟨BitVec.ofBool (a.val.getLsbD i.val.toNat),
      BitVec.ofBool (a.inv.getLsbD i.val.toNat)⟩
    (allX 1)

/-! ### Wiring: bits are carried with their state. -/

def extract (start len : Nat) (a : LV w) : LV len :=
  ⟨a.val.extractLsb' start len, a.inv.extractLsb' start len⟩

def reverse (a : LV w) : LV w := ⟨a.val.reverse, a.inv.reverse⟩

def append (a : LV n) (b : LV m) : LV (n + m) :=
  ⟨a.val ++ b.val, a.inv ++ b.inv⟩

def replicate (k : Nat) (a : LV w) : LV (w * k) :=
  ⟨a.val.replicate k, a.inv.replicate k⟩

/-- `casez` matching: a `Z` in either value matches anything; every other
bit must be identical, `X` included. -/
def matchZ (a item : LV w) : Bool :=
  let dontCare := (a.val &&& a.inv) ||| (item.val &&& item.inv)
  ((a.val ^^^ item.val) ||| (a.inv ^^^ item.inv)) &&& ~~~dontCare == 0#w

/-! ## Known inputs

On fully known operands every four-state operator is the two-state one. A
four-state model applied to known inputs therefore agrees with its two-state
model, and the theorems proved about the latter carry over. These are `simp`
lemmas so that such an agreement is proved by unfolding both models. -/

@[simp] theorem val_ofBV (a : BitVec w) : (ofBV a).val = a := rfl
@[simp] theorem inv_ofBV (a : BitVec w) : (ofBV a).inv = 0#w := rfl
@[simp] theorem known_ofBV (a : BitVec w) : (ofBV a).known = true := by
  simp [known]

/-- Selection on the two bit vectors is selection of the vector. -/
@[simp] theorem ite_eq_if (c : Bool) (a b : LV w) :
    ite c a b = if c then a else b := by
  cases c <;> rfl

@[simp] theorem guard_true (r : BitVec w) : guard true r = ofBV r := rfl
@[simp] theorem guard_false (r : BitVec w) : guard false r = allX w := rfl

@[simp] theorem ofBV_ite (p : Prop) [Decidable p] (a b : BitVec w) :
    ofBV (if p then a else b) = if p then ofBV a else ofBV b := by
  split <;> rfl

@[simp] theorem ofBV_inj (a b : BitVec w) : (ofBV a = ofBV b) = (a = b) := by
  simp [ofBV]

@[simp] theorem isTrue_ofBV (c : BitVec 1) :
    isTrue (ofBV c) = (c == 1#1) := by
  simp [isTrue, ofBV]

@[simp] theorem same_ofBV (a b : BitVec w) :
    same (ofBV a) (ofBV b) = (a == b) := by
  simp [same, ofBV]

@[simp] theorem not_ofBV (a : BitVec w) : not (ofBV a) = ofBV (~~~a) := by
  ext i hi <;> simp [not, ofBV]
@[simp] theorem and_ofBV (a b : BitVec w) :
    and (ofBV a) (ofBV b) = ofBV (a &&& b) := by
  ext i hi <;> simp [and, ofBV]
@[simp] theorem or_ofBV (a b : BitVec w) :
    or (ofBV a) (ofBV b) = ofBV (a ||| b) := by
  ext i hi <;> simp [or, ofBV]
@[simp] theorem xor_ofBV (a b : BitVec w) :
    xor (ofBV a) (ofBV b) = ofBV (a ^^^ b) := by
  ext i hi <;> simp [xor, ofBV]

@[simp] theorem andR_ofBV (a : BitVec w) :
    andR (ofBV a) = ofBV (BitVec.ofBool (a == BitVec.allOnes w)) := by
  by_cases h : a = BitVec.allOnes w
  · simp [andR, h]
  · have hne : ¬ (~~~a = 0#w) := fun h' =>
      h (by simpa using congrArg (~~~·) h')
    have hb : (a == BitVec.allOnes w) = false := by simpa using h
    simp [andR, hne, hb]

@[simp] theorem orR_ofBV (a : BitVec w) :
    orR (ofBV a) = ofBV (BitVec.ofBool (a != 0#w)) := by
  by_cases h : a = 0#w
  · simp [orR, h]
  · have hb : (a == 0#w) = false := by simpa using h
    simp [orR, bne, hb]

@[simp] theorem eq_ofBV (a b : BitVec w) :
    eq (ofBV a) (ofBV b) = ofBV (BitVec.ofBool (a == b)) := by
  by_cases h : a = b
  · simp [eq, h]
  · have hne : ¬ (a ^^^ b = 0#w) := fun h' =>
      h (BitVec.xor_eq_zero_iff.mp h')
    have hb : (a == b) = false := by simpa using h
    simp [eq, hne, hb]

@[simp] theorem ne_ofBV (a b : BitVec w) :
    ne (ofBV a) (ofBV b) = ofBV (BitVec.ofBool (a != b)) := by
  by_cases h : a = b
  · simp [ne, h]
  · have hb : (a == b) = false := by simpa using h
    simp [ne, bne, hb]

@[simp] theorem shlN_ofBV (a : BitVec w) (k : Nat) :
    shlN (ofBV a) k = ofBV (a <<< k) := by
  ext i hi <;> simp [shlN, ofBV]
@[simp] theorem shrN_ofBV (a : BitVec w) (k : Nat) :
    shrN (ofBV a) k = ofBV (a >>> k) := by
  ext i hi <;> simp [shrN, ofBV]
@[simp] theorem sarN_ofBV (a : BitVec w) (k : Nat) :
    sarN (ofBV a) k = ofBV (a.sshiftRight k) := by
  ext i hi <;> simp [sarN, ofBV, BitVec.getElem_sshiftRight]
@[simp] theorem shl_ofBV (a : BitVec w) (s : BitVec m) :
    shl (ofBV a) (ofBV s) = ofBV (Rohd.shl a s) := by
  ext i hi <;> simp [shl, ofBV, known]
@[simp] theorem shr_ofBV (a : BitVec w) (s : BitVec m) :
    shr (ofBV a) (ofBV s) = ofBV (Rohd.shr a s) := by
  ext i hi <;> simp [shr, ofBV, known]
@[simp] theorem sar_ofBV (a : BitVec w) (s : BitVec m) :
    sar (ofBV a) (ofBV s) = ofBV (Rohd.sar a s) := by
  ext i hi <;> simp [sar, ofBV, known, BitVec.sshiftRight_eq',
    BitVec.getElem_sshiftRight]

@[simp] theorem mux_ofBV (c : BitVec 1) (a b : LV w) :
    mux (ofBV c) a b = if c = 1#1 then a else b := by
  by_cases h : c = 1#1 <;> simp [mux, h]

@[simp] theorem extract_ofBV (start len : Nat) (a : BitVec w) :
    extract start len (ofBV a) = ofBV (a.extractLsb' start len) := by
  ext i hi <;> simp [extract, ofBV]
@[simp] theorem append_ofBV (a : BitVec n) (b : BitVec m) :
    append (ofBV a) (ofBV b) = ofBV (a ++ b) := by
  ext i hi <;> simp [append, ofBV]
@[simp] theorem replicate_ofBV (k : Nat) (a : BitVec w) :
    replicate k (ofBV a) = ofBV (a.replicate k) := by
  ext i hi <;> simp [replicate, ofBV]

/-- An index within the vector selects the two-state bit. -/
theorem index_ofBV (a : BitVec w) (i : BitVec m) (h : i.toNat < w) :
    index (ofBV a) (ofBV i) = ofBV (BitVec.ofBool (a.getLsbD i.toNat)) := by
  ext j hj <;> simp [index, ofBV, known, h]

/-! ## Unknown inputs

`a.stands c` says that `c` is one of the two-state values `a` may have: they
agree wherever `a` is known. The operators treat an unknown bit as either
value: applying the two-state operator to values the operands stand for gives
a value the four-state result stands for. One evaluation with unknown operand
bits therefore covers every way of filling them in.

This holds for the operators here, not for a model as a whole: an `if`
whose condition is unknown takes its else branch (see `isTrue`), which hides
the possibility that the condition is true. -/

/-- `c` is a two-state value that `a` may have. -/
def stands (a : LV w) (c : BitVec w) : Prop :=
  c &&& ~~~a.inv = a.val &&& ~~~a.inv

theorem stands_ofBV (a : BitVec w) : stands (ofBV a) a := by simp [stands]

theorem stands_allX (c : BitVec w) : stands (allX w) c := by
  simp [stands, allX]

/-- A known vector stands only for its value. -/
theorem eq_of_stands_known {a : LV w} {c : BitVec w} (h : stands a c)
    (hk : a.known = true) : c = a.val := by
  simp only [known, beq_iff_eq] at hk
  simpa [stands, hk] using h

/-- A guarded operator is sound when its guard makes the result exact. -/
theorem stands_guard {k : Bool} {r c : BitVec w} (h : k = true → c = r) :
    stands (guard k r) c := by
  cases k
  · exact stands_allX c
  · simp [h rfl, stands_ofBV]

theorem stands_not {a : LV w} {x : BitVec w} (hx : stands a x) :
    stands (not a) (~~~x) := by
  simp only [stands, not] at *
  ext i hi
  have hx := congrArg (·.getLsbD i) hx
  simp [hi] at hx ⊢
  cases h1 : a.val[i] <;> cases h2 : a.inv[i] <;> cases h3 : x[i] <;>
    simp_all

theorem stands_and {a b : LV w} {x y : BitVec w} (hx : stands a x)
    (hy : stands b y) : stands (and a b) (x &&& y) := by
  simp only [stands, and] at *
  ext i hi
  have hx := congrArg (·.getLsbD i) hx
  have hy := congrArg (·.getLsbD i) hy
  simp [hi] at hx hy ⊢
  cases h1 : a.val[i] <;> cases h2 : a.inv[i] <;> cases h3 : b.val[i] <;>
    cases h4 : b.inv[i] <;> cases h5 : x[i] <;> cases h6 : y[i] <;> simp_all

theorem stands_or {a b : LV w} {x y : BitVec w} (hx : stands a x)
    (hy : stands b y) : stands (or a b) (x ||| y) := by
  simp only [stands, or] at *
  ext i hi
  have hx := congrArg (·.getLsbD i) hx
  have hy := congrArg (·.getLsbD i) hy
  simp [hi] at hx hy ⊢
  cases h1 : a.val[i] <;> cases h2 : a.inv[i] <;> cases h3 : b.val[i] <;>
    cases h4 : b.inv[i] <;> cases h5 : x[i] <;> cases h6 : y[i] <;> simp_all

theorem stands_xor {a b : LV w} {x y : BitVec w} (hx : stands a x)
    (hy : stands b y) : stands (xor a b) (x ^^^ y) := by
  simp only [stands, xor] at *
  ext i hi
  have hx := congrArg (·.getLsbD i) hx
  have hy := congrArg (·.getLsbD i) hy
  simp [hi] at hx hy ⊢
  cases h1 : a.val[i] <;> cases h2 : a.inv[i] <;> cases h3 : b.val[i] <;>
    cases h4 : b.inv[i] <;> cases h5 : x[i] <;> cases h6 : y[i] <;> simp_all

/-- Arithmetic, relational comparison, and every other operator that yields
`X` unless all of its operands are known. -/
theorem stands_guard₂ {a b : LV w} {x y : BitVec w} (f : BitVec w →
    BitVec w → BitVec m) (hx : stands a x) (hy : stands b y) :
    stands (guard (a.known && b.known) (f a.val b.val)) (f x y) := by
  apply stands_guard
  intro h
  simp only [Bool.and_eq_true] at h
  rw [eq_of_stands_known hx h.1, eq_of_stands_known hy h.2]

/-- An `if` is not sound in this sense: with an unknown condition it yields
its else value, although the condition may be true. -/
theorem if_not_sound :
    ¬ ∀ (c : LV 1) (x : BitVec 1), stands c x →
      stands (ite (isTrue c) (ofBV 1#1) (ofBV 0#1))
        (if x = 1#1 then 1#1 else 0#1) := by
  intro h
  have := h (allX 1) 1#1 (stands_allX _)
  simp [stands, isTrue, allX, ofBV] at this

end LV

/-- Whether `a` is the vector recorded as the numbers `val` and `inv`. -/
def LV.agrees (val inv : Option Nat) (a : LV w) : Bool :=
  val == some a.val.toNat && inv == some a.inv.toNat

end Rohd
