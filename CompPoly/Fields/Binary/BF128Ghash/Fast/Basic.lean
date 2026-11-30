/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

import all CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Kernel
public import CompPoly.Fields.Binary.BF128Ghash.Impl
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.InjSurj

/-!
# The fast GHASH carrier as a field

This module relates `FastBF128Ghash` to the specification `ConcreteBF128Ghash` and
transports the field structure. `toConcrete` is `BF128Ghash.ofFast`, which reads the two
limbs as one 128-bit word. Each operation commutes with it (`toConcrete_mul`,
`toConcrete_inv`, and so on), the `Field` instance is pulled back along it, and `ringEquiv`
is the ring isomorphism. The multiplication and inversion lemmas restate
`BF128Ghash.ofFast_mul` and `BF128Ghash.ofFast_inv` from
`CompPoly.Fields.Binary.BF128Ghash.Arithmetic`.

Natural and integer powers use the binary exponentiation `FastBF128Ghash.npow`, and
inversion uses the Itoh–Tsujii chain of the specification.
-/

public section

namespace BF128Ghash

open BinaryField

namespace Fast

namespace FastBF128Ghash

/-! ### Words -/

/-- The two limbs read as one 128-bit word, `lo` first. -/
def toBitVec (v : FastBF128Ghash) : BitVec 128 := BitVec.ofNat 128 v.toNat

/-- Split a 128-bit word into two limbs. -/
def ofBitVec (b : BitVec 128) : FastBF128Ghash := ofNat b.toNat

@[simp] theorem toNat_toBitVec (v : FastBF128Ghash) : v.toBitVec.toNat = v.toNat := by
  rw [toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNat_lt v)]

theorem ofBitVec_toBitVec (v : FastBF128Ghash) : ofBitVec (toBitVec v) = v := by
  rw [ofBitVec, toNat_toBitVec, ofNat_toNat]

theorem toBitVec_ofBitVec (b : BitVec 128) : toBitVec (ofBitVec b) = b := by
  rw [toBitVec, ofBitVec, toNat_ofNat, Nat.mod_eq_of_lt b.isLt, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-! ### The bridge to the specification -/

/-- The specification element with the same polynomial-basis word: `BF128Ghash.ofFast`. -/
def toConcrete (v : FastBF128Ghash) : ConcreteBF128Ghash := BF128Ghash.ofFast v

/-- The fast element with the same polynomial-basis word: `BF128Ghash.toFast`. -/
def ofConcrete (x : ConcreteBF128Ghash) : FastBF128Ghash := BF128Ghash.toFast x

@[simp] theorem toNat_toConcrete (v : FastBF128Ghash) :
    (toConcrete v).toBitVec.toNat = v.toNat := toNat_ofFast v

@[simp] theorem toConcrete_ofConcrete (x : ConcreteBF128Ghash) : toConcrete (ofConcrete x) = x :=
  ofFast_toFast x

@[simp] theorem ofConcrete_toConcrete (v : FastBF128Ghash) : ofConcrete (toConcrete v) = v :=
  toFast_ofFast v

theorem toConcrete_injective : Function.Injective toConcrete :=
  Function.LeftInverse.injective ofConcrete_toConcrete

theorem toConcrete_eq_iff (v : FastBF128Ghash) (x : ConcreteBF128Ghash) :
    toConcrete v = x ↔ v.toNat = x.toBitVec.toNat :=
  ofFast_eq_iff v x

/-! ### Operations -/

instance : Zero FastBF128Ghash := ⟨zero⟩
instance : One FastBF128Ghash := ⟨one⟩
instance : Add FastBF128Ghash := ⟨add⟩
instance : Neg FastBF128Ghash := ⟨id⟩
instance : Sub FastBF128Ghash := ⟨add⟩
instance : Mul FastBF128Ghash := ⟨mul⟩
instance : Inv FastBF128Ghash := ⟨inv⟩
instance : SMul ℕ FastBF128Ghash := ⟨fun n x ↦ if n % 2 = 0 then 0 else x⟩
instance : SMul ℤ FastBF128Ghash := ⟨fun n x ↦ if n % 2 = 0 then 0 else x⟩
instance : NatCast FastBF128Ghash := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩
instance : IntCast FastBF128Ghash := ⟨fun n ↦ if n % 2 = 0 then 0 else 1⟩

theorem zero_def : (0 : FastBF128Ghash) = zero := by rfl
theorem one_def : (1 : FastBF128Ghash) = one := by rfl
theorem add_def (a b : FastBF128Ghash) : a + b = add a b := by rfl
@[simp] theorem neg_def (a : FastBF128Ghash) : -a = a := by rfl
theorem sub_def (a b : FastBF128Ghash) : a - b = a + b := by rfl
theorem mul_def (a b : FastBF128Ghash) : a * b = mul a b := by rfl
theorem inv_def (a : FastBF128Ghash) : a⁻¹ = inv a := by rfl

@[simp] theorem toConcrete_zero : toConcrete 0 = 0 := by rfl
@[simp] theorem toConcrete_one : toConcrete 1 = 1 := by rfl

@[simp] theorem toConcrete_add (a b : FastBF128Ghash) :
    toConcrete (a + b) = toConcrete a + toConcrete b := by
  rw [toConcrete_eq_iff, BF128Ghash.toBitVec_add, BitVec.toNat_xor, toNat_toConcrete,
    toNat_toConcrete, add_def, toNat_add]

/-- Not a simp lemma: `neg_def` rewrites `-a` to `a` first. -/
theorem toConcrete_neg (a : FastBF128Ghash) : toConcrete (-a) = -toConcrete a := by rfl

@[simp] theorem toConcrete_sub (a b : FastBF128Ghash) :
    toConcrete (a - b) = toConcrete a - toConcrete b :=
  toConcrete_add a b

@[simp] theorem toConcrete_mul (a b : FastBF128Ghash) :
    toConcrete (a * b) = toConcrete a * toConcrete b :=
  ofFast_mul a b

theorem toConcrete_square (a : FastBF128Ghash) :
    toConcrete (square a) = BF128Ghash.square (toConcrete a) :=
  ofFast_square a

theorem toConcrete_powTwoPow (a : FastBF128Ghash) (k : ℕ) :
    toConcrete (powTwoPow a k) = BF128Ghash.powTwoPow (toConcrete a) k :=
  ofFast_powTwoPow a k

@[simp] theorem toConcrete_inv (a : FastBF128Ghash) : toConcrete a⁻¹ = (toConcrete a)⁻¹ :=
  ofFast_inv a

theorem toConcrete_npowGo (acc base : FastBF128Ghash) (n : ℕ) :
    toConcrete (npowGo acc base n) = toConcrete acc * toConcrete base ^ n := by
  induction n using Nat.strong_induction_on generalizing acc base with
  | _ n ih =>
    rw [npowGo]
    by_cases h0 : n = 0
    · simp [h0]
    · by_cases h1 : n = 1
      · simp [h1, ← mul_def]
      · simp only [h0, h1, ↓reduceIte]
        rw [ih (n / 2) (by omega), toConcrete_square, BF128Ghash.square,
          ← pow_two, ← pow_mul]
        conv_rhs => rw [← Nat.div_add_mod n 2]
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · simp [h]
        · simp only [h, ↓reduceIte, ← mul_def, toConcrete_mul, pow_succ]
          ring

theorem toConcrete_npow (a : FastBF128Ghash) (n : ℕ) :
    toConcrete (npow a n) = toConcrete a ^ n := by
  rw [npow, toConcrete_npowGo, ← one_def, toConcrete_one, _root_.one_mul]

theorem toConcrete_ite_zero {p : Prop} [Decidable p] (x : FastBF128Ghash) :
    toConcrete (if p then 0 else x) = if p then 0 else toConcrete x := by
  split <;> rfl

theorem toConcrete_nsmul (n : ℕ) (x : FastBF128Ghash) : toConcrete (n • x) = n • toConcrete x :=
  toConcrete_ite_zero x

theorem toConcrete_zsmul (n : ℤ) (x : FastBF128Ghash) : toConcrete (n • x) = n • toConcrete x :=
  toConcrete_ite_zero x

theorem toConcrete_natCast (n : ℕ) :
    toConcrete (n : FastBF128Ghash) = (n : ConcreteBF128Ghash) := by
  show toConcrete (if n % 2 = 0 then 0 else 1) = natCast n
  rw [natCast]
  split <;> rfl

theorem toConcrete_intCast (n : ℤ) :
    toConcrete (n : FastBF128Ghash) = (n : ConcreteBF128Ghash) := by
  show toConcrete (if n % 2 = 0 then 0 else 1) = intCast n
  rw [intCast]
  split <;> rfl

/-! ### The field -/

instance : Pow FastBF128Ghash ℕ := ⟨npow⟩

theorem pow_def (a : FastBF128Ghash) (n : ℕ) : a ^ n = npow a n := by rfl

@[simp] theorem toConcrete_pow (a : FastBF128Ghash) (n : ℕ) :
    toConcrete (a ^ n) = toConcrete a ^ n :=
  toConcrete_npow a n

instance instCommRing : CommRing FastBF128Ghash :=
  toConcrete_injective.commRing toConcrete toConcrete_zero toConcrete_one toConcrete_add
    toConcrete_mul toConcrete_neg toConcrete_sub toConcrete_nsmul toConcrete_zsmul
    toConcrete_npow toConcrete_natCast toConcrete_intCast

/-- The GHASH field on two limbs, with binary exponentiation and Itoh–Tsujii inversion. -/
instance instField : Field FastBF128Ghash where
  __ := instCommRing
  inv := Inv.inv
  zpow := zpowRec fun n a ↦ npow a n
  zpow_zero' a := toConcrete_injective (by
    show toConcrete (npow a 0) = _
    rw [toConcrete_npow, pow_zero, toConcrete_one])
  zpow_succ' n a := toConcrete_injective (by
    show toConcrete (npow a (n + 1)) = toConcrete (npow a n * a)
    rw [toConcrete_mul, toConcrete_npow, toConcrete_npow, pow_succ])
  zpow_neg' _ _ := rfl
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (α := ConcreteBF128Ghash)
    (by rw [← toConcrete_zero, ← toConcrete_one, h])⟩
  mul_inv_cancel a ha := toConcrete_injective (by
    rw [toConcrete_mul, toConcrete_inv, toConcrete_one]
    exact mul_inv_cancel₀ fun h0 ↦ ha (toConcrete_injective (by rw [h0, toConcrete_zero])))
  inv_zero := toConcrete_injective (by rw [toConcrete_inv, toConcrete_zero, _root_.inv_zero])
  qsmul := _
  nnqsmul := _

theorem zpow_def (a : FastBF128Ghash) (n : ℤ) : a ^ n = zpowRec (fun n a ↦ npow a n) n a := by rfl

/-- The fast GHASH field has characteristic two. -/
instance : CharP FastBF128Ghash 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 rfl

/-- The fast GHASH field is finite. -/
instance : Finite FastBF128Ghash := Finite.of_injective _ toConcrete_injective

/-- The fast carrier is ring-isomorphic to the specification field. -/
def ringEquiv : FastBF128Ghash ≃+* ConcreteBF128Ghash where
  toFun := toConcrete
  invFun := ofConcrete
  left_inv := ofConcrete_toConcrete
  right_inv := toConcrete_ofConcrete
  map_mul' := toConcrete_mul
  map_add' := toConcrete_add

@[simp] theorem ringEquiv_apply (a : FastBF128Ghash) : ringEquiv a = toConcrete a := by rfl

@[simp] theorem ringEquiv_symm_apply (x : ConcreteBF128Ghash) : ringEquiv.symm x = ofConcrete x :=
  by rfl

end FastBF128Ghash

end Fast

end BF128Ghash
