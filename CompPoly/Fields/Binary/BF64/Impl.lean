/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Schleicher
-/
module

import all CompPoly.Fields.Binary.BF64.Fast.Defs
public import CompPoly.Fields.Binary.BF64.Reduce
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The computable `GF(2^64)` carrier

An element stores a `UInt64` word whose bit `i` is the coefficient of `x^i`. Addition is `xor`,
multiplication is a carry-less product followed by `reduce`, and inversion is the
Itoh-Tsujii addition chain. The carrier maps into `AdjoinRoot basePoly` through
`BF64.toQuot`, so Mathlib's field theory applies while the operations stay executable.
The nominal carrier separates this polynomial presentation from raw words and binary towers.
`ofBitVec` and `toBitVec` expose its coordinates; field numerals use characteristic-two casts.
Finiteness is supplied as a proposition, with cardinality stated using `Nat.card`. Enumeration
is an explicit proof-side choice and is never constructed during native module startup.

## Main definitions

* `BF64` — the nominal carrier with `Add`, `Mul`, `Inv`, `CommRing` and `Field`.
* `BF64.ofBitVec`, `BF64.toBitVec` — explicit maps to and from its 64-bit coordinates.
* `BF64.ofUInt64`, `BF64.toUInt64` — the constructor and the stored machine word.
* `BF64.toQuot` — the bridge into `BF64Quot`.
* `BF64.powTwoPow` — repeated squaring, `a ^ (2 ^ k)`.
* `BF64.invItohTsujii` — inversion by the Itoh-Tsujii addition chain.

## Main statements

* `BF64.toQuot_add`, `BF64.toQuot_mul` — the bridge is a ring homomorphism.
* `BF64.toQuot_injective`, `BF64.toQuot_surjective` — it is a bijection.
* `BF64.mul_invItohTsujii` — the addition chain really inverts.
* `BF64.nat_card_bf64` — `Nat.card BF64 = 2 ^ 64`.
* `BF64.mul_eq_mulFast`, `BF64.powTwoPow_eq_powTwoPowFast`, `BF64.invItohTsujii_eq_invFast`,
  `BF64.npow_eq_npowFast` — the `@[csimp]` lemmas that route compiled code to the word kernel.

## Implementation notes

The algebraic instances are written out field-by-field rather than obtained from
`Function.Injective.commRing`. That transport takes the bridge map as *data*, which makes
the whole structure noncomputable and shadows the computable `Mul` and `Pow`; because
`CompPoly.Extension.Ext.mul` reaches through the base field's `Field` instance, a
noncomputable base field would take the extension in `BF64/Ext3.lean` down with it too.
The `#guard` checks in `tests/CompPolyTests/Fields/Binary/BF64.lean` run the compiled
arithmetic and so fail the build if this ever regresses.

`Pow` is `BF64.npow`, which is `npowBinRec`, binary exponentiation, matching
`CompPoly.Extension.Ext.instPowNat`. The linear `npowRec` would need `2 ^ 64`
multiplications for a full-order exponent and is unusable in the kernel. Integer powers use
`zpowRec` over `BF64.npow` for the same reason.

The operations above are the specification, stated on bit vectors. Compiled code runs the
word kernel of `CompPoly.Fields.Binary.BF64.Fast.Defs` instead. Each `@[csimp]` lemma
replaces a specification operation by its kernel version. Each one precedes the first
definition or instance that calls the operation, so the instances, `Ext2`, `Ext3` and every
caller compile to the kernel. `CompPoly.Fields.Binary.BF64.Fast.Kernel` proves the kernel
correct on natural numbers, and `BF64.toNat_reduce` connects that statement to `reduce`.
-/

@[expose] public section

open Polynomial BinaryField

/-- An element of `GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`, stored in a polynomial basis. -/
structure BF64 where
  /-- Construct a field element from its polynomial-basis word. -/
  ofUInt64 ::
  /-- The polynomial-basis word: bit `i` is the coefficient of `X^i`. -/
  toUInt64 : UInt64
  deriving DecidableEq, BEq

namespace BF64

/-- The polynomial-basis coordinates: bit `i` is the coefficient of `X^i`. -/
@[inline] def toBitVec (a : BF64) : BitVec 64 := a.toUInt64.toBitVec

/-- Construct a field element from its polynomial-basis bits. -/
@[inline] def ofBitVec (a : BitVec 64) : BF64 := ofUInt64 (UInt64.ofBitVec a)

/-- Reading the coordinates of a constructed element recovers the input word. -/
@[simp] theorem toBitVec_ofBitVec (a : BitVec 64) : (ofBitVec a).toBitVec = a := rfl

/-- Reconstructing an element from its coordinates recovers that element. -/
@[simp] theorem ofBitVec_toBitVec (a : BF64) : ofBitVec a.toBitVec = a := rfl

/-- The coordinates of an element built from a word are the bits of that word. -/
@[simp] theorem toBitVec_ofUInt64 (u : UInt64) : (ofUInt64 u).toBitVec = u.toBitVec := rfl

/-- The word of an element built from its coordinates. -/
@[simp] theorem toUInt64_ofBitVec (a : BitVec 64) :
    (ofBitVec a).toUInt64 = UInt64.ofBitVec a := rfl

/-- The coordinates are the bits of the stored word. -/
theorem toBitVec_eq (a : BF64) : a.toBitVec = a.toUInt64.toBitVec := rfl

/-- The coordinates and the stored word denote the same natural number. -/
@[simp] theorem toNat_toBitVec (a : BF64) : a.toBitVec.toNat = a.toUInt64.toNat := rfl

/-- The stored word uniquely determines a field element. -/
theorem toUInt64_injective : Function.Injective toUInt64 := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

/-- Polynomial-basis bits uniquely determine a field element. -/
theorem toBitVec_injective : Function.Injective toBitVec := fun _ _ h ↦
  toUInt64_injective (UInt64.toBitVec_inj.mp h)

/-- Elements with equal polynomial-basis coordinates are equal. -/
@[ext] theorem ext {a b : BF64} (h : a.toBitVec = b.toBitVec) : a = b :=
  toBitVec_injective h

/-- The equivalence between field elements and their polynomial-basis coordinates. -/
def equivBitVec : BF64 ≃ BitVec 64 where
  toFun := toBitVec
  invFun := ofBitVec
  left_inv := ofBitVec_toBitVec
  right_inv := toBitVec_ofBitVec

instance : LawfulBEq BF64 where
  eq_of_beq {a b} h := toUInt64_injective (eq_of_beq h)
  rfl {a} := by
    change (a.toUInt64 == a.toUInt64) = true
    exact BEq.rfl

instance : Repr BF64 := ⟨fun a prec => reprPrec a.toBitVec prec⟩

instance : Zero BF64 := ⟨ofUInt64 0⟩
instance : One BF64 := ⟨ofUInt64 1⟩
instance : Inhabited BF64 := ⟨0⟩

/-- Zero has every polynomial-basis coefficient equal to zero. -/
@[simp] theorem toBitVec_zero : (0 : BF64).toBitVec = 0#64 := rfl

/-- One has only its constant coefficient equal to one. -/
@[simp] theorem toBitVec_one : (1 : BF64).toBitVec = 1#64 := rfl

/-- Addition in characteristic two is coefficientwise `xor`. -/
instance : Add BF64 := ⟨fun a b => ofUInt64 (a.toUInt64 ^^^ b.toUInt64)⟩

/-- Negation is the identity in characteristic two. -/
instance : Neg BF64 := ⟨fun a => a⟩

instance : Sub BF64 := ⟨fun a b => ofUInt64 (a.toUInt64 ^^^ b.toUInt64)⟩

/-- The stored word of a sum is the exclusive-or of the stored words. -/
@[simp] theorem toUInt64_add (a b : BF64) : (a + b).toUInt64 = a.toUInt64 ^^^ b.toUInt64 := rfl

/-- Multiply by reducing the carry-less product of the polynomial-basis words. -/
def mul (a b : BF64) : BF64 :=
  ofBitVec (reduce (carryLessMul (w := 128) a.toBitVec b.toBitVec))

/-- Multiplication on the word kernel `BF64.Fast.mul`. Compiled code runs this in place of
`mul`. -/
def mulFast (a b : BF64) : BF64 := ofUInt64 (Fast.mul a.toUInt64 b.toUInt64)

/-- The word kernel multiplies as the specification does. -/
theorem ofUInt64_mul (u v : UInt64) :
    ofUInt64 (Fast.mul u v) = mul (ofUInt64 u) (ofUInt64 v) := by
  refine toBitVec_injective (BitVec.eq_of_toNat_eq ?_)
  have hlt : carryLessMulNat u.toNat v.toNat 64 < 2 ^ 128 := carryLessMulNat_lt _ _ v.toNat_lt
  rw [mul, toBitVec_ofBitVec, toNat_reduce, toNat_carryLessMul _ _ (by omega), toNat_toBitVec,
    Fast.toNat_mul, toNat_toBitVec, toNat_toBitVec, Nat.mod_eq_of_lt hlt]

@[csimp] theorem mul_eq_mulFast : @mul = @mulFast := by
  funext a b
  rw [mulFast, ofUInt64_mul]

instance : Mul BF64 := ⟨mul⟩

/-- The polynomial denoted by a carrier value. -/
noncomputable def toPolyBF64 (a : BF64) : Polynomial (ZMod 2) :=
  toPoly a.toBitVec

/-- The bridge into the quotient. -/
noncomputable def toQuot (a : BF64) : BF64Quot :=
  AdjoinRoot.mk basePoly (toPolyBF64 a)

/-! ## Equation lemmas for the operations -/

/-- Addition unfolds to `xor`. -/
theorem add_def (a b : BF64) : a + b = ofBitVec (a.toBitVec ^^^ b.toBitVec) := rfl

/-- Multiplication uses the named executable product. -/
theorem mul_def (a b : BF64) : a * b = mul a b := rfl

/-- The product word is the reduced carry-less product of the input words. -/
@[simp] theorem toBitVec_mul (a b : BF64) :
    (a * b).toBitVec = reduce (carryLessMul (w := 128) a.toBitVec b.toBitVec) := rfl

/-- The stored word of a product is the word kernel's product. -/
@[simp] theorem toUInt64_mul (a b : BF64) : (a * b).toUInt64 = Fast.mul a.toUInt64 b.toUInt64 := by
  rw [mul_def, mul_eq_mulFast, mulFast]

/-! ## The bridge is a ring homomorphism -/

@[simp] theorem toPolyBF64_zero : toPolyBF64 0 = 0 := by
  show toPoly (0 : BitVec 64) = 0
  exact toPoly_zero_eq_zero

@[simp] theorem toQuot_zero : toQuot 0 = 0 := by
  rw [toQuot, toPolyBF64_zero, map_zero]

@[simp] theorem toPolyBF64_add (a b : BF64) :
    toPolyBF64 (a + b) = toPolyBF64 a + toPolyBF64 b := by
  change toPoly (a.toBitVec ^^^ b.toBitVec) = toPoly a.toBitVec + toPoly b.toBitVec
  exact toPoly_xor _ _

@[simp] theorem toQuot_add (a b : BF64) : toQuot (a + b) = toQuot a + toQuot b := by
  rw [toQuot, toQuot, toQuot, toPolyBF64_add, map_add]

/-- Multiplication agrees with the quotient's, because `reduce` computes the remainder. -/
@[simp] theorem toQuot_mul (a b : BF64) : toQuot (a * b) = toQuot a * toQuot b := by
  rw [toQuot, toQuot, toQuot, ← map_mul, toPolyBF64, toBitVec_mul, toPoly_reduce,
    toPoly_carryLessMul _ _ (by omega)]
  rw [AdjoinRoot.mk_eq_mk, toPolyBF64, toPolyBF64]
  exact ⟨-(toPoly a.toBitVec * toPoly b.toBitVec / basePoly), by
    rw [EuclideanDomain.mod_eq_sub_mul_div]; ring⟩

/-- Distinct carrier values denote distinct quotient elements.

A difference of two carrier values has degree below 64, while the modulus has degree
exactly 64, so the modulus can divide it only when it is zero. -/
theorem toQuot_injective : Function.Injective toQuot := by
  intro a b h
  have hsub : toPolyBF64 a - toPolyBF64 b = toPoly (a.toBitVec ^^^ b.toBitVec) := by
    rw [toPoly_xor, toPolyBF64, toPolyBF64]
    exact ZMod2Poly.sub_eq_add _ _
  have hdvd : basePoly ∣ toPolyBF64 a - toPolyBF64 b := AdjoinRoot.mk_eq_mk.mp h
  have hzero : toPoly (a.toBitVec ^^^ b.toBitVec) = 0 := by
    by_contra hnz
    have hne : toPolyBF64 a - toPolyBF64 b ≠ 0 := by rw [hsub]; exact hnz
    have hle := Polynomial.degree_le_of_dvd hdvd hne
    rw [hsub, basePoly_degree] at hle
    exact absurd (toPoly_degree_lt_w (w := 64) (by norm_num)
      (a.toBitVec ^^^ b.toBitVec)) (not_lt.mpr hle)
  have hxor : a.toBitVec ^^^ b.toBitVec = 0 := by
    by_contra hnz
    exact ((toPoly_ne_zero_iff_ne_zero (a.toBitVec ^^^ b.toBitVec)).mpr hnz) hzero
  exact toBitVec_injective (BitVec.xor_eq_zero_iff.mp hxor)

/-! ## Algebraic structure

Every law is discharged by pushing through the injective `toQuot` into the quotient,
where it holds because `BF64Quot` is a commutative ring. The instances are
built field-by-field rather than by `Function.Injective.commRing`, because that transport
takes `toQuot` as data and would make the operations noncomputable.
-/

@[simp] theorem toPolyBF64_one : toPolyBF64 1 = 1 :=
  toPoly_one_eq_one (w := 64) (by norm_num)

@[simp] theorem toQuot_one : toQuot 1 = 1 := by
  rw [toQuot, toPolyBF64_one, map_one]

theorem toQuot_inj {a b : BF64} : toQuot a = toQuot b ↔ a = b :=
  ⟨fun h => toQuot_injective h, fun h => h ▸ rfl⟩

/-- Addition is self-cancelling: the field has characteristic two. -/
theorem add_self (a : BF64) : a + a = 0 := by
  apply toBitVec_injective
  exact BitVec.xor_self

/-! ### Scalar and power operations

Scalar multiples use the additive recursion. Natural casts use parity, and integer casts
use the corresponding natural cast and negation. Raw polynomial-basis words enter through
`ofBitVec`, independently of numeral casting.
-/

instance : SMul ℕ BF64 := ⟨nsmulRec⟩
instance : SMul ℤ BF64 := ⟨zsmulRec nsmulRec⟩

/-- Cast a natural number by its parity in characteristic two. -/
@[inline] def natCast (n : ℕ) : BF64 := if n % 2 = 0 then 0 else 1

instance : NatCast BF64 := ⟨natCast⟩

/-- Casting a successor adds the multiplicative unit. -/
theorem natCast_succ (n : ℕ) : natCast (n + 1) = natCast n + 1 := by
  apply toBitVec_injective
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    simp [natCast, Nat.add_mod, h, add_def]

instance : IntCast BF64 := ⟨Int.castDef⟩

/-- Binary exponentiation, `a ^ n`. Compiled code runs `npowFast` instead. -/
def npow (a : BF64) (n : ℕ) : BF64 := npowBinRec n a

/-- `npow` agrees with the linear `npowRec`. Mathlib's `npowRec_eq_npowBinRec` needs a
`Monoid`, which is not available until `mul_assoc` below, so a local semigroup supplies
associativity from the quotient. -/
private theorem npow_eq_npowRec' (a : BF64) (n : ℕ) : npow a n = npowRec n a := by
  have hassoc : ∀ x y z : BF64, x * y * z = x * (y * z) := fun x y z =>
    toQuot_injective (by simp only [toQuot_mul, mul_assoc])
  let _ : Semigroup BF64 := { mul := (· * ·), mul_assoc := hassoc }
  rw [npow, ← npowBinRecAuto, ← npowRec_eq_npowBinRec]

private theorem toQuot_npow' (a : BF64) (n : ℕ) : toQuot (npow a n) = toQuot a ^ n := by
  rw [npow_eq_npowRec']
  induction n with
  | zero => rw [npowRec, pow_zero, toQuot_one]
  | succ k ih => rw [npowRec, toQuot_mul, ih, pow_succ]

/-- The word kernel's binary exponentiation computes `acc * base ^ n`. -/
theorem toQuot_npowGo (acc base : UInt64) (n : ℕ) :
    toQuot (ofUInt64 (Fast.npowGo acc base n)) =
      toQuot (ofUInt64 acc) * toQuot (ofUInt64 base) ^ n := by
  induction n using Nat.strong_induction_on generalizing acc base with
  | _ n ih =>
    rw [Fast.npowGo]
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1, ofUInt64_mul, ← mul_def, toQuot_mul]
      · simp only [h0, h1, ↓reduceIte]
        rw [ih (n / 2) (by omega), Fast.square_eq_mul, ofUInt64_mul, ← mul_def, toQuot_mul,
          ← pow_two, ← pow_mul]
        conv_rhs => rw [← Nat.div_add_mod n 2]
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · simp [h]
        · simp only [h, ↓reduceIte, ofUInt64_mul, ← mul_def, toQuot_mul, pow_succ]
          ring

/-- Binary exponentiation on the word kernel `BF64.Fast.npow`. Compiled code runs this in
place of `npow`. -/
def npowFast (a : BF64) (n : ℕ) : BF64 := ofUInt64 (Fast.npow a.toUInt64 n)

@[csimp] theorem npow_eq_npowFast : @npow = @npowFast := by
  funext a n
  refine toQuot_injective ?_
  rw [toQuot_npow', npowFast, Fast.npow, toQuot_npowGo]
  exact (one_mul _).symm.trans (congrArg (· * toQuot a ^ n) toQuot_one.symm)

instance : Pow BF64 ℕ := ⟨npow⟩

theorem npow_def (a : BF64) (n : ℕ) : a ^ n = npowBinRec n a := rfl

/-! ### The commutative-ring structure

Every law is discharged by pushing through the injective `toQuot` into `BF64Quot`,
where it holds because the quotient is a commutative ring. The instances are written out
field-by-field rather than via `Function.Injective.commRing`: that transport takes `toQuot`
as *data*, which would make the whole structure noncomputable and shadow the computable
operations. This mirrors `CompPoly.Extension.Ext.instCommRing`.
-/

theorem toQuot_neg (a : BF64) : toQuot (-a) = -toQuot a := by
  show toQuot a = -toQuot a
  rw [eq_neg_iff_add_eq_zero, ← toQuot_add, add_self, toQuot_zero]

theorem toQuot_sub (a b : BF64) : toQuot (a - b) = toQuot a - toQuot b := by
  show toQuot (a + b) = toQuot a - toQuot b
  rw [toQuot_add, sub_eq_add_neg]
  congr 1
  rw [← toQuot_neg b]
  rfl

instance : AddCommGroup BF64 where
  add_assoc a b c := toQuot_injective (by simp only [toQuot_add, add_assoc])
  zero_add a := toQuot_injective (by simp only [toQuot_add, toQuot_zero, zero_add])
  add_zero a := toQuot_injective (by simp only [toQuot_add, toQuot_zero, add_zero])
  add_comm a b := toQuot_injective (by simp only [toQuot_add, add_comm])
  neg_add_cancel a :=
    toQuot_injective (by simp only [toQuot_add, toQuot_neg, toQuot_zero, neg_add_cancel])
  sub_eq_add_neg a b :=
    toQuot_injective (by simp only [toQuot_sub, toQuot_add, toQuot_neg, sub_eq_add_neg])
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec nsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

/-- `npowBinRec` agrees with the linear `npowRec`, so the power can be reasoned about by
ordinary recursion on the exponent while still *evaluating* by binary exponentiation.
Mathlib's `npowBinRec_succ` needs a `Semigroup`, which is not available until `mul_assoc`
below, so associativity is supplied here from the quotient. -/
theorem npow_eq_npowRec (a : BF64) (n : ℕ) : a ^ n = npowRec n a := npow_eq_npowRec' a n

theorem toQuot_npow (a : BF64) (n : ℕ) : toQuot (a ^ n) = toQuot a ^ n := toQuot_npow' a n

/-- The quotient inherits characteristic two from `GF(2)`. -/
instance : CharP (BF64Quot) 2 := by
  have : CharP (ZMod 2) 2 := inferInstance
  exact charP_of_injective_algebraMap' (ZMod 2) 2

theorem toQuot_natCast (n : ℕ) : toQuot (n : BF64) = (n : BF64Quot) := by
  induction n with
  | zero => show toQuot 0 = _; rw [toQuot_zero, Nat.cast_zero]
  | succ k ih =>
    change toQuot (natCast k) = _ at ih
    change toQuot (natCast (k + 1)) = _
    rw [natCast_succ, toQuot_add, ih, toQuot_one, Nat.cast_succ]

instance : CommRing BF64 where
  left_distrib a b c := toQuot_injective (by simp only [toQuot_mul, toQuot_add, mul_add])
  right_distrib a b c := toQuot_injective (by simp only [toQuot_mul, toQuot_add, add_mul])
  zero_mul a := toQuot_injective (by simp only [toQuot_mul, toQuot_zero, zero_mul])
  mul_zero a := toQuot_injective (by simp only [toQuot_mul, toQuot_zero, mul_zero])
  mul_assoc a b c := toQuot_injective (by simp only [toQuot_mul, mul_assoc])
  one_mul a := toQuot_injective (by simp only [toQuot_mul, toQuot_one, one_mul])
  mul_one a := toQuot_injective (by simp only [toQuot_mul, toQuot_one, mul_one])
  mul_comm a b := toQuot_injective (by simp only [toQuot_mul, mul_comm])
  npow n x := x ^ n
  npow_zero x := toQuot_injective (by simp only [toQuot_npow, toQuot_one, pow_zero])
  npow_succ n x := toQuot_injective (by simp only [toQuot_npow, toQuot_mul, pow_succ])
  natCast n := (n : BF64)
  natCast_zero := toQuot_injective (by simp only [toQuot_natCast, toQuot_zero, Nat.cast_zero])
  natCast_succ n :=
    toQuot_injective (by simp only [toQuot_natCast, toQuot_add, toQuot_one, Nat.cast_succ])
  intCast n := (n : BF64)
  intCast_ofNat n := rfl
  intCast_negSucc n := rfl

/-! ### Inversion by Itoh-Tsujii

Inversion uses the Itoh-Tsujii addition chain: `a⁻¹ = a^(2^64 - 2) = (a^(2^63 - 1))^2`,
with `a^(2^k - 1)` built along `1, 2, 3, 6, 7, 14, 15, 30, 31, 62, 63`. This is an
explicit algorithm rather than an existence proof, so the resulting inverse evaluates.
`BF128Ghash.inv_itoh_tsujii` is the analogous chain at degree 128.
-/

/-- Repeated squaring: `a ^ (2 ^ k)`. -/
def powTwoPow (a : BF64) (k : ℕ) : BF64 :=
  match k with
  | 0 => a
  | n + 1 => powTwoPow (a * a) n

/-- Repeated squaring on the word kernel `BF64.Fast.powTwoPow`. Compiled code runs this in
place of `powTwoPow`. -/
def powTwoPowFast (a : BF64) (k : ℕ) : BF64 := ofUInt64 (Fast.powTwoPow a.toUInt64 k)

/-- The word kernel's repeated squaring agrees with the specification's. -/
theorem ofUInt64_powTwoPow (u : UInt64) (k : ℕ) :
    ofUInt64 (Fast.powTwoPow u k) = powTwoPow (ofUInt64 u) k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih => rw [Fast.powTwoPow, powTwoPow, ih, Fast.square_eq_mul, ofUInt64_mul, mul_def]

@[csimp] theorem powTwoPow_eq_powTwoPowFast : @powTwoPow = @powTwoPowFast := by
  funext a k
  rw [powTwoPowFast, ofUInt64_powTwoPow]

theorem toQuot_powTwoPow (a : BF64) (k : ℕ) :
    toQuot (powTwoPow a k) = toQuot a ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => simp only [powTwoPow, pow_zero, pow_one]
  | succ n ih =>
    simp only [powTwoPow]
    rw [ih, toQuot_mul, ← sq, ← pow_mul, pow_succ, mul_comm]

/-- The multiplicative inverse, by the Itoh-Tsujii addition chain, with `0⁻¹ = 0`. -/
def invItohTsujii (a : BF64) : BF64 :=
  if a = 0 then 0 else
    let u1 := a
    let u2 := powTwoPow u1 1 * u1
    let u3 := powTwoPow u2 1 * u1
    let u6 := powTwoPow u3 3 * u3
    let u7 := powTwoPow u6 1 * u1
    let u14 := powTwoPow u7 7 * u7
    let u15 := powTwoPow u14 1 * u1
    let u30 := powTwoPow u15 15 * u15
    let u31 := powTwoPow u30 1 * u1
    let u62 := powTwoPow u31 31 * u31
    let u63 := powTwoPow u62 1 * u1
    u63 * u63

/-- Inversion on the word kernel `BF64.Fast.inv`. Compiled code runs this in place of
`invItohTsujii`. -/
def invFast (a : BF64) : BF64 := ofUInt64 (Fast.inv a.toUInt64)

/-- The word kernel inverts as the specification does. -/
theorem ofUInt64_inv (u : UInt64) : ofUInt64 (Fast.inv u) = invItohTsujii (ofUInt64 u) := by
  rw [Fast.inv, invItohTsujii]
  by_cases h : u = 0
  · subst h
    rfl
  · have h1 : (u == 0) = false := by simpa using h
    have h2 : ofUInt64 u ≠ 0 := fun h' ↦ h (congrArg toUInt64 h')
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, ofUInt64_mul, ofUInt64_powTwoPow,
      ← mul_def]

@[csimp] theorem invItohTsujii_eq_invFast : @invItohTsujii = @invFast := by
  funext a
  rw [invFast, ofUInt64_inv]

/-- The exponent identity behind one Itoh-Tsujii step. -/
private theorem chain_exponent (n m : ℕ) :
    (2 ^ n - 1) * 2 ^ m + (2 ^ m - 1) = 2 ^ (n + m) - 1 := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_add]
  generalize 2 ^ n = A at *
  generalize 2 ^ m = B at *
  cases A with
  | zero => omega
  | succ a =>
    cases B with
    | zero => omega
    | succ b => simp [Nat.succ_mul, Nat.mul_succ]

/-- The target of chain step `k`: `a ^ (2 ^ k - 1)`. -/
private noncomputable def chainTarget (q : BF64Quot) (k : ℕ) :
    BF64Quot := q ^ (2 ^ k - 1)

/-- The Itoh-Tsujii step: combining the `n`- and `m`-targets gives the `n + m`-target. -/
private theorem chainTarget_step {q x y : BF64Quot} {n m : ℕ}
    (hx : x = chainTarget q n) (hy : y = chainTarget q m) :
    x ^ (2 ^ m) * y = chainTarget q (n + m) := by
  rw [hx, hy, chainTarget, chainTarget, chainTarget, ← pow_mul, ← pow_add, chain_exponent]

/-- The Itoh-Tsujii chain computes `a ^ (2 ^ 64 - 2)`. -/
theorem toQuot_invItohTsujii (a : BF64) (h : a ≠ 0) :
    toQuot (invItohTsujii a) = toQuot a ^ (2 ^ 64 - 2) := by
  rw [invItohTsujii, ite_eq_right h]
  set q := toQuot a with hq
  have e1 : toQuot a = chainTarget q 1 := by
    simp only [chainTarget, hq]; norm_num
  have e2 : toQuot (powTwoPow a 1 * a) = chainTarget q 2 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e1 e1
  have e3 : toQuot (powTwoPow (powTwoPow a 1 * a) 1 * a) = chainTarget q 3 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e2 e1
  set u3 := powTwoPow (powTwoPow a 1 * a) 1 * a with hu3
  have e6 : toQuot (powTwoPow u3 3 * u3) = chainTarget q 6 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e3 e3
  set u6 := powTwoPow u3 3 * u3 with hu6
  have e7 : toQuot (powTwoPow u6 1 * a) = chainTarget q 7 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e6 e1
  set u7 := powTwoPow u6 1 * a with hu7
  have e14 : toQuot (powTwoPow u7 7 * u7) = chainTarget q 14 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e7 e7
  set u14 := powTwoPow u7 7 * u7 with hu14
  have e15 : toQuot (powTwoPow u14 1 * a) = chainTarget q 15 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e14 e1
  set u15 := powTwoPow u14 1 * a with hu15
  have e30 : toQuot (powTwoPow u15 15 * u15) = chainTarget q 30 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e15 e15
  set u30 := powTwoPow u15 15 * u15 with hu30
  have e31 : toQuot (powTwoPow u30 1 * a) = chainTarget q 31 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e30 e1
  set u31 := powTwoPow u30 1 * a with hu31
  have e62 : toQuot (powTwoPow u31 31 * u31) = chainTarget q 62 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e31 e31
  set u62 := powTwoPow u31 31 * u31 with hu62
  have e63 : toQuot (powTwoPow u62 1 * a) = chainTarget q 63 := by
    rw [toQuot_mul, toQuot_powTwoPow]
    exact chainTarget_step e62 e1
  set u63 := powTwoPow u62 1 * a with hu63
  rw [toQuot_mul, e63, chainTarget, ← pow_add]
  congr 1

/-! ### The field structure

`BF64Quot` is a field because `basePoly` is irreducible, and `toQuot` is an
injective ring homomorphism onto it, so the carrier is a field too. Following
`CompPoly.Extension.Ext.instField`, the structure is assembled field-by-field so that every
operation stays computable.
-/

theorem toQuot_eq_zero_iff {a : BF64} : toQuot a = 0 ↔ a = 0 := by
  rw [← toQuot_zero]
  exact ⟨fun h => toQuot_injective h, fun h => h ▸ rfl⟩

theorem exists_pair_ne : ∃ x y : BF64, x ≠ y :=
  ⟨0, 1, by decide +kernel⟩

/-- The carrier is in bijection with `Fin (2 ^ 64)`, by its underlying representation. -/
def equivFin : BF64 ≃ Fin (2 ^ 64) where
  toFun a := a.toBitVec.toFin
  invFun i := ofBitVec (BitVec.ofFin i)
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite BF64 := Finite.of_equiv (Fin (2 ^ 64)) equivFin.symm

/-- `BF64` has `2 ^ 64` elements, independently of an enumeration. -/
theorem nat_card_bf64 : Nat.card BF64 = 2 ^ 64 := by
  rw [Nat.card_congr equivFin, Nat.card_fin]

-- Stated for any enumeration, since `BF64` has no global `Fintype` instance.
set_option linter.concreteInstances false in
/-- Any enumeration of `BF64` has `2 ^ 64` elements. -/
theorem card_bf64 [Fintype BF64] : Fintype.card BF64 = 2 ^ 64 := by
  rw [← Nat.card_eq_fintype_card, nat_card_bf64]

/-- The bridge is surjective: it is injective between finite types of equal cardinality. -/
theorem toQuot_surjective : Function.Surjective toQuot := by
  refine (toQuot_injective.bijective_of_nat_card_le ?_).2
  rw [nat_card_bf64, Nat.card_eq_fintype_card, card_bf64Quot]

/-- The Itoh-Tsujii inverse really is a multiplicative inverse. -/
theorem mul_invItohTsujii {a : BF64} (h : a ≠ 0) : a * invItohTsujii a = 1 := by
  have hq : toQuot a ≠ 0 := fun hz => h (toQuot_eq_zero_iff.mp hz)
  refine toQuot_injective ?_
  rw [toQuot_mul, toQuot_invItohTsujii a h, toQuot_one, ← pow_succ']
  have hcard : toQuot a ^ (2 ^ 64 - 1) = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (toQuot a) hq
    rwa [card_bf64Quot] at this
  rw [show 2 ^ 64 - 2 + 1 = 2 ^ 64 - 1 from by norm_num]
  exact hcard

/-- Every nonzero carrier value has a multiplicative inverse. -/
theorem exists_mul_inv {a : BF64} (h : a ≠ 0) : ∃ b : BF64, a * b = 1 :=
  ⟨invItohTsujii a, mul_invItohTsujii h⟩

/-- Inversion is the Itoh-Tsujii chain, so it evaluates. -/
instance : Inv BF64 := ⟨invItohTsujii⟩

instance : Div BF64 := ⟨fun a b => a * invItohTsujii b⟩

/-- Inversion unfolds to the Itoh-Tsujii chain. -/
theorem inv_def (a : BF64) : a⁻¹ = invItohTsujii a := rfl

/-- Division unfolds to multiplication by the Itoh-Tsujii inverse. -/
theorem div_def (a b : BF64) : a / b = a * invItohTsujii b := rfl

@[simp] theorem inv_zero_bf64 : (0 : BF64)⁻¹ = 0 := by
  rw [inv_def, invItohTsujii, ite_eq_left rfl]

/-- `BF64` satisfies `IsField`, the bundled-data-free form of the field axioms. -/
theorem isField_bf64 : IsField BF64 where
  exists_pair_ne := exists_pair_ne
  mul_comm := mul_comm
  mul_inv_cancel := fun h => exists_mul_inv h

/-- The carrier is a field, `GF(2^64)`.

Assembled field-by-field around the explicit Itoh-Tsujii inverse, so inversion and division
evaluate rather than being extracted from an existence proof. -/
instance : Field BF64 where
  inv := invItohTsujii
  div a b := a * invItohTsujii b
  div_eq_mul_inv _ _ := rfl
  zpow := zpowRec fun n a ↦ npow a n
  zpow_zero' a := toQuot_injective (by
    show toQuot (a ^ (0 : ℕ)) = toQuot 1
    rw [toQuot_npow, pow_zero, toQuot_one])
  zpow_succ' n a := toQuot_injective (by
    show toQuot (a ^ (n + 1 : ℕ)) = toQuot (a ^ n * a)
    rw [toQuot_mul, toQuot_npow, toQuot_npow, pow_succ])
  zpow_neg' _ _ := rfl
  exists_pair_ne := exists_pair_ne
  mul_inv_cancel _ h := mul_invItohTsujii h
  inv_zero := inv_zero_bf64
  qsmul := (Rat.castRec · * ·)
  nnqsmul := (NNRat.castRec · * ·)

/-- Integer powers use the binary exponentiation `npow`, so compiled code runs
`BF64.Fast.npow` for them too. -/
theorem zpow_def (a : BF64) (n : ℤ) : a ^ n = zpowRec (fun n a ↦ npow a n) n a := rfl

/-- The base field has characteristic two, inherited through the bridge. -/
instance : CharP BF64 2 where
  cast_eq_zero_iff n := by
    rw [← toQuot_eq_zero_iff, toQuot_natCast]
    exact (CharP.cast_eq_zero_iff (BF64Quot) 2 n)

end BF64
