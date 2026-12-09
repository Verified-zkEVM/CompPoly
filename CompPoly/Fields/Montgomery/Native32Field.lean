/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin, Georgios Raikos
-/
module

public import CompPoly.Fields.Basic
public import CompPoly.Fields.Montgomery.Native32
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith

/-!
# Fast 32-bit Montgomery Fields

The bounded carrier, conversions, arithmetic, and field instances built on `Native32` reduction.
-/

@[expose] public section

namespace Montgomery
namespace Native32

/-- Per-field data for a fast 32-bit Montgomery field. -/
class Mont32Field (modulus : ℕ) where
  /-- `modulus` is prime. -/
  prime : modulus.Prime
  /-- `modulus` as a 32-bit word. -/
  modulus32 : UInt32
  /-- `modulus` as a 64-bit word. -/
  modulus64 : UInt64
  /-- `2^32 mod modulus`, the Montgomery representation of one. -/
  rModModulus : UInt32
  /-- `(2^32)^2 mod modulus`, used to enter Montgomery form. -/
  r2ModModulus : UInt64
  /-- `-modulus⁻¹ mod 2^32`, used by Montgomery reduction. -/
  montgomeryNegInv : UInt32
  modulus32_toNat : modulus32.toNat = modulus := by decide
  modulus64_toNat : modulus64.toNat = modulus := by decide
  two_lt_modulus : 2 < modulus := by decide
  modulus_lt_two_pow_31 : modulus < 2 ^ 31 := by decide
  rModModulus_toNat : rModModulus.toNat = 2 ^ 32 % modulus := by decide
  r2ModModulus_toNat : r2ModModulus.toNat = (2 ^ 32) ^ 2 % modulus := by decide
  montgomeryNegInv_mul_modulus_mod_two_pow_32 :
    (montgomeryNegInv.toNat * modulus) % 2 ^ 32 = 2 ^ 32 - 1 := by decide

attribute [simp] Mont32Field.modulus32_toNat Mont32Field.modulus64_toNat
  Mont32Field.rModModulus_toNat Mont32Field.r2ModModulus_toNat
  Mont32Field.modulus_lt_two_pow_31

attribute [-simp] Nat.reducePow

/-- The fast carrier for a prime modulus: a native word below `modulus`,
interpreted as a Montgomery residue. At runtime this erases to `UInt32`. -/
@[implicit_reducible]
def FastField (modulus : ℕ) [Mont32Field modulus] : Type :=
  { x : UInt32 // x.toNat < modulus }

section
variable {modulus : ℕ} [P : Mont32Field modulus]

instance : DecidableEq (FastField modulus) :=
  inferInstanceAs (DecidableEq { x : UInt32 // x.toNat < modulus })

namespace Mont32Field

instance : Fact (Nat.Prime modulus) := ⟨P.prime⟩

@[simp]
theorem modulus_pos : 0 < modulus := Nat.zero_lt_of_lt P.two_lt_modulus

@[simp] theorem modulus32_pos : 0 < P.modulus32.toNat := by simp
@[simp] theorem modulus64_pos : 0 < P.modulus64.toNat := by simp
@[simp] theorem modulus32_lt_two_pow_31 : P.modulus32.toNat < 2 ^ 31 := by simp
@[simp] theorem modulus64_lt_two_pow_31 : P.modulus64.toNat < 2 ^ 31 := by simp

@[simp] theorem modulus_lt_two_pow_32 : modulus < 2 ^ 32 := by
  linarith [P.modulus_lt_two_pow_31]

theorem modulus_sq_lt_two_pow_64 : modulus ^ 2 < 2 ^ 64 := by
  nlinarith [P.modulus_lt_two_pow_32]

theorem two_ne_zero : (2 : ZMod modulus) ≠ 0 := by
  intro h
  have hdvd : modulus ∣ 2 := (ZMod.natCast_eq_zero_iff 2 modulus).mp h
  exact (Nat.not_le_of_gt P.two_lt_modulus) (Nat.le_of_dvd (by decide) hdvd)

theorem two_pow_32_ne_zero : ((2 ^ 32 : ℕ) : ZMod modulus) ≠ 0 := by
  simp [two_ne_zero]

theorem r2ModModulus_lt_modulus : (2 ^ 32) ^ 2 % modulus < modulus := by
  exact Nat.mod_lt _ P.modulus_pos

end Mont32Field

instance : NeZero modulus := ⟨P.modulus_pos.ne'⟩

/-! ## Implementation -/

/-- Montgomery reduction for inputs known to be below `p * 2^32`. -/
@[inline]
def reduce (x : UInt64) (h : x.toNat < modulus * 2 ^ 32) : FastField modulus :=
  .mk (reduceRaw P.modulus32 P.modulus64 P.montgomeryNegInv x) <| by
    nth_rw 4 [← P.modulus32_toNat]
    apply reduceRaw_lt <;> simp_all

namespace FastField

/-! ### Conversions -/

/-- Build a fast element from a canonical natural representative. -/
@[inline]
def ofCanonicalNat (n : ℕ) (h : n < modulus) : FastField modulus :=
  reduce (UInt64.ofNat n * P.r2ModModulus) <| by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat', P.r2ModModulus_toNat,
      Nat.mod_mul_mod]
    apply Nat.mod_lt_of_lt
    have hr : (2 ^ 32) ^ 2 % modulus < modulus := Nat.mod_lt _ P.modulus_pos
    have h1 : n * ((2 ^ 32) ^ 2 % modulus) < modulus * modulus :=
      Nat.mul_lt_mul_of_lt_of_lt h hr
    have h2 : modulus * modulus < modulus * 2 ^ 32 :=
      (Nat.mul_lt_mul_left P.modulus_pos).mpr P.modulus_lt_two_pow_32
    exact lt_trans h1 h2

/-- Convert a natural number into fast Montgomery representation. -/
@[inline]
def ofNat (modulus : ℕ) [P : Mont32Field modulus] (n : ℕ) : FastField modulus :=
  ofCanonicalNat (n % modulus) (Nat.mod_lt _ P.modulus_pos)

/-- Convert a 32-bit word into fast Montgomery representation. -/
@[inline]
def ofUInt32 (modulus : ℕ) [P : Mont32Field modulus] (x : UInt32) : FastField modulus :=
  reduce (x.toUInt64 * P.r2ModModulus) <| by
    simp only [UInt64.toNat_mul, UInt32.toNat_toUInt64, P.r2ModModulus_toNat]
    apply Nat.mod_lt_of_lt
    have hr : (2 ^ 32) ^ 2 % modulus < modulus := Nat.mod_lt _ P.modulus_pos
    have hx : x.toNat < 2 ^ 32 := UInt32.toNat_lt x
    have h1 : x.toNat * ((2 ^ 32) ^ 2 % modulus) < 2 ^ 32 * modulus :=
      Nat.mul_lt_mul_of_lt_of_lt hx hr
    rwa [mul_comm modulus]

/-- Convert from the canonical `ZMod` field into fast Montgomery form. -/
@[inline]
def ofField (x : ZMod modulus) : FastField modulus :=
  ofCanonicalNat x.val (ZMod.val_lt x)

/-- Convert an integer into fast Montgomery representation. -/
@[inline]
def ofInt (modulus : ℕ) [P : Mont32Field modulus] (n : Int) : FastField modulus :=
  ofField (n : ZMod modulus)

/-- Convert a fast element to its canonical native-word representative. -/
@[inline]
def toUInt32 (x : FastField modulus) : UInt32 := Subtype.val <|
  reduce (modulus := modulus) x.val.toUInt64 <| by
    rw [UInt32.toNat_toUInt64]
    nlinarith [x.property, P.modulus_pos]

/-- Convert a fast element to its canonical natural representative. -/
@[inline]
def toNat (x : FastField modulus) : ℕ := x.toUInt32.toNat

/-- Convert a fast element to the canonical `ZMod` field. -/
@[inline]
def toField (x : FastField modulus) : ZMod modulus := (x.toNat : ZMod modulus)
end FastField

open FastField

/-! ### Field operations -/

/-- The zero fast element. -/
def zero (modulus : ℕ) [P : Mont32Field modulus] : FastField modulus := .mk 0 <| by simp

/-- The one fast element. -/
def one (modulus : ℕ) [P : Mont32Field modulus] : FastField modulus := .mk P.rModModulus <| by
  simp [Nat.mod_lt _ P.modulus_pos]

/-- Fast modular addition in Montgomery form. -/
@[inline]
def add (x y : FastField modulus) : FastField modulus :=
  .mk (conditionalSubtract P.modulus32 (x.val + y.val)) <| by
    simp_rw [← P.modulus32_toNat]
    apply conditionalSubtract_lt
    simp only [UInt32.toNat_add, P.modulus32_toNat]
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    linarith [x.property, y.property]

/-- Fast modular negation in Montgomery form. -/
@[inline]
def neg (x : FastField modulus) : FastField modulus :=
  if hx : x.val = 0 then
    zero modulus
  else
    .mk (P.modulus32 - x.val) <| by
      have hle : x.val ≤ P.modulus32 := by
        simp [Nat.le_of_lt, UInt32.le_iff_toNat_le, x.property]
      simp [UInt32.toNat_sub_of_le _ _ hle]
      rw [← UInt32.toNat_inj] at hx
      change x.val.toNat ≠ 0 at hx
      omega

/-- Fast modular subtraction in Montgomery form. -/
@[inline]
def sub (x y : FastField modulus) : FastField modulus :=
  if hyx : y.val ≤ x.val then
    .mk (x.val - y.val) <| by
      rw [UInt32.toNat_sub_of_le _ _ hyx]
      have := x.property
      omega
  else
    .mk (x.val + P.modulus32 - y.val) <| by
      simp only [UInt32.le_iff_toNat_le] at hyx
      have hsum_lt : x.val.toNat + modulus < 2 ^ 32 := by
        have := x.property
        have := P.modulus_lt_two_pow_31
        omega
      have hyle : y.val ≤ x.val + P.modulus32 := by
        simp only [UInt32.le_iff_toNat_le, UInt32.toNat_add, P.modulus32_toNat,
          Nat.mod_eq_of_lt hsum_lt]
        have := y.property
        omega
      rw [UInt32.toNat_sub_of_le _ _ hyle, UInt32.toNat_add, P.modulus32_toNat,
        Nat.mod_eq_of_lt hsum_lt]
      have := y.property
      omega

/-- Fast modular multiplication in Montgomery form. -/
@[inline]
def mul (x y : FastField modulus) : FastField modulus :=
  reduce (x.val.toUInt64 * y.val.toUInt64) (by
    simp only [UInt64.toNat_mul, UInt32.toNat_toUInt64]
    have hprod : x.val.toNat * y.val.toNat < 2 ^ 64 := by
      nlinarith [x.property, y.property, P.modulus_sq_lt_two_pow_64]
    rw [Nat.mod_eq_of_lt hprod]
    nlinarith [x.property, y.property, P.modulus_lt_two_pow_32, P.modulus_pos])

/-- Fast squaring. -/
@[inline]
def square (x : FastField modulus) : FastField modulus := mul x x

/-- Exponentiation over the fast representation using repeated squaring. -/
@[specialize]
def pow (x : FastField modulus) (n : ℕ) : FastField modulus :=
  @npowBinRec (FastField modulus) ⟨one modulus⟩ ⟨mul⟩ n x

/-- Inversion in Montgomery form via Fermat's little theorem (`x⁻¹ = x^(p-2)`),
by binary exponentiation (`pow`). -/
@[inline]
def inv (x : FastField modulus) : FastField modulus :=
  pow x (modulus - 2)

/-- Division through inversion and fast multiplication. -/
@[inline]
def div (x y : FastField modulus) : FastField modulus :=
  mul x (inv y)

instance : Zero (FastField modulus) := ⟨zero modulus⟩
instance : One (FastField modulus) := ⟨one modulus⟩
instance : Add (FastField modulus) where add
instance : Neg (FastField modulus) where neg
instance : Sub (FastField modulus) where sub
instance : Mul (FastField modulus) where mul
instance : Inv (FastField modulus) where inv
instance : Div (FastField modulus) where div

theorem zero_def : (0 : FastField modulus) = zero modulus := rfl
theorem one_def : (1 : FastField modulus) = one modulus := rfl
theorem add_def (x y : FastField modulus) : x + y = add x y := rfl
theorem neg_def (x : FastField modulus) : -x = neg x := rfl
theorem sub_def (x y : FastField modulus) : x - y = sub x y := rfl
theorem mul_def (x y : FastField modulus) : x * y = mul x y := rfl
theorem inv_def (x : FastField modulus) : x⁻¹ = inv x := rfl
theorem div_def (x y : FastField modulus) : x / y = x * y⁻¹ := rfl
theorem square_def (x : FastField modulus) : square x = x * x := rfl

instance : NatCast (FastField modulus) := ⟨ofNat modulus⟩
instance : IntCast (FastField modulus) := ⟨ofInt modulus⟩

instance : SMul ℕ (FastField modulus) where
  smul n x := ofNat modulus n * x

instance : SMul Int (FastField modulus) where
  smul n x := ofInt modulus n * x

instance : Pow (FastField modulus) ℕ where pow

instance : Pow (FastField modulus) Int where
  pow x n :=
    match n with
    | Int.ofNat k => pow x k
    | Int.negSucc k => pow (inv x) (k + 1)

instance : NNRatCast (FastField modulus) where
  nnratCast q := ofField (q : ZMod modulus)

instance : RatCast (FastField modulus) where
  ratCast q := ofField (q : ZMod modulus)

instance : SMul ℚ≥0 (FastField modulus) where
  smul q x := ofField (q • toField x)

instance : SMul ℚ (FastField modulus) where
  smul q x := ofField (q • toField x)

/-! ## Correctness -/

/-! ### Reduction and conversions -/

private theorem reduce_val_toNat_cast {x : UInt64}
    (h : x.toNat < modulus * 2 ^ 32) :
    ((reduce x h).val.toNat : ZMod modulus) =
      (x.toNat : ZMod modulus) * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ := by
  apply reduceRaw_cast <;>
    simp [P.montgomeryNegInv_mul_modulus_mod_two_pow_32, P.two_ne_zero, *]

@[simp]
theorem FastField.val_toNat_lt (x : FastField modulus) : x.val.toNat < modulus := x.property

theorem toNat_lt_modulus {x : FastField modulus} : toNat x < modulus := by
  simp [FastField.toNat, FastField.toUInt32]

private theorem toField_eq_val_toNat_cast_mul_inv {x : FastField modulus} :
    toField x =
      (x.val.toNat : ZMod modulus) * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ := by
  have hb : (x.val.toUInt64).toNat < modulus * 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64]; nlinarith [x.property, P.modulus_pos]
  rw [show toField x
        = (x.val.toUInt64.toNat : ZMod modulus) * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ from
      reduce_val_toNat_cast (P := P) (x := x.val.toUInt64) hb, UInt32.toNat_toUInt64]

private theorem val_toNat_cast_eq_toField_mul {x : FastField modulus} :
    (x.val.toNat : ZMod modulus) =
      toField x * ((2 ^ 32 : ℕ) : ZMod modulus) := by
  rw [toField_eq_val_toNat_cast_mul_inv, mul_assoc]
  rw [inv_mul_cancel₀ P.two_pow_32_ne_zero, mul_one]

private theorem ofCanonicalNat_val_toNat_cast {n : ℕ} (h : n < modulus) :
    ((ofCanonicalNat n h).val.toNat : ZMod modulus) =
      (n : ZMod modulus) * ((2 ^ 32 : ℕ) : ZMod modulus) := by
  have hb : (UInt64.ofNat n * P.r2ModModulus).toNat < modulus * 2 ^ 32 := by
    simp only [UInt64.toNat_mul, UInt64.toNat_ofNat', P.r2ModModulus_toNat, Nat.mod_mul_mod]
    apply Nat.mod_lt_of_lt
    have hr : (2 ^ 32) ^ 2 % modulus < modulus := Nat.mod_lt _ P.modulus_pos
    have h1 : n * ((2 ^ 32) ^ 2 % modulus) < modulus * modulus :=
      Nat.mul_lt_mul_of_lt_of_lt h hr
    have h2 : modulus * modulus < modulus * 2 ^ 32 :=
      (Nat.mul_lt_mul_left P.modulus_pos).mpr P.modulus_lt_two_pow_32
    exact lt_trans h1 h2
  rw [show ((ofCanonicalNat n h).val.toNat : ZMod modulus)
        = ((UInt64.ofNat n * P.r2ModModulus).toNat : ZMod modulus)
            * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ from
      reduce_val_toNat_cast (P := P) (x := UInt64.ofNat n * P.r2ModModulus) hb]
  simp only [Nat.cast_pow, Nat.cast_ofNat, UInt64.toNat_mul, UInt64.toNat_ofNat',
    P.r2ModModulus_toNat, Nat.mod_mul_mod]
  have hprod : n * ((2 ^ 32) ^ 2 % modulus) < 2 ^ 64 := by
    nlinarith [P.r2ModModulus_lt_modulus, P.modulus_sq_lt_two_pow_64]
  rw [Nat.mod_eq_of_lt hprod]
  grind

@[simp]
theorem toField_ofCanonicalNat {n : ℕ} (h : n < modulus) :
    toField (ofCanonicalNat n h) = (n : ZMod modulus) := by
  rw [toField_eq_val_toNat_cast_mul_inv, ofCanonicalNat_val_toNat_cast, mul_assoc]
  rw [mul_inv_cancel₀ P.two_pow_32_ne_zero, mul_one]

@[simp]
theorem toNat_ofCanonicalNat {n : ℕ} (h : n < modulus) :
    toNat (ofCanonicalNat n h) = n :=
  natCast_inj_of_lt (toField_ofCanonicalNat h) toNat_lt_modulus h

/-- Converting from the canonical field to fast form and back is the identity. -/
@[simp]
theorem toField_ofField (x : ZMod modulus) : toField (ofField x) = x := by
  simp [ofField, toField_ofCanonicalNat]

/-- Converting from fast form to the canonical field and back is the identity. -/
@[simp]
theorem ofField_toField (x : FastField modulus) : ofField (toField x) = x := by
  apply Subtype.ext
  apply UInt32.toNat_inj.mp
  apply natCast_inj_of_lt
  · rw [val_toNat_cast_eq_toField_mul, toField_ofField]
    rw [val_toNat_cast_eq_toField_mul]
  · simp
  · simp

/-- The canonical-field interpretation distinguishes fast values. -/
theorem toField_injective : Function.Injective (toField (modulus := modulus)) :=
  Function.LeftInverse.injective ofField_toField

/-! ### Field operations -/

/-- `toField` maps fast zero to canonical zero. -/
@[simp]
theorem toField_zero : toField (0 : FastField modulus) = 0 := by
  simp [toField_eq_val_toNat_cast_mul_inv, zero_def, zero]

/-- `toField` maps fast one to canonical one. -/
@[simp]
theorem toField_one : toField (1 : FastField modulus) = 1 := by
  simp only [toField_eq_val_toNat_cast_mul_inv, one_def, one,
    Mont32Field.rModModulus_toNat, ZMod.natCast_mod]
  exact mul_inv_cancel₀ P.two_pow_32_ne_zero

/-- Fast addition agrees with addition in the canonical field. -/
@[simp]
theorem toField_add (x y : FastField modulus) : toField (x + y) = toField x + toField y := by
  rw [toField_eq_val_toNat_cast_mul_inv, toField_eq_val_toNat_cast_mul_inv (x := x),
    toField_eq_val_toNat_cast_mul_inv (x := y), add_def, add]
  have hred := conditionalSubtract_cast (p32 := P.modulus32) (u := x.val + y.val)
  rw [P.modulus32_toNat] at hred
  rw [hred, UInt32.toNat_add]
  have hsum_lt : x.val.toNat + y.val.toNat < 2 ^ 32 := by
    nlinarith [x.property, y.property, P.modulus_lt_two_pow_31]
  rw [Nat.mod_eq_of_lt hsum_lt, Nat.cast_add]
  ring

/-- Fast subtraction agrees with subtraction in the canonical field. -/
@[simp]
theorem toField_sub (x y : FastField modulus) : toField (x - y) = toField x - toField y := by
  rw [toField_eq_val_toNat_cast_mul_inv, toField_eq_val_toNat_cast_mul_inv (x := x),
    toField_eq_val_toNat_cast_mul_inv (x := y)]
  simp only [sub_def]
  by_cases hyx : y.val ≤ x.val
  · simp only [sub, hyx, ↓reduceDIte]
    rw [UInt32.toNat_sub_of_le _ _ hyx]
    rw [Nat.cast_sub (by
      rw [UInt32.le_iff_toNat_le] at hyx
      exact hyx)]
    ring
  · have hsum_lt : x.val.toNat + modulus < 2 ^ 32 := by
      have htwo := P.modulus_lt_two_pow_31
      have := x.property; omega
    have hsum_eq : (x.val + P.modulus32).toNat = x.val.toNat + modulus := by
      rw [UInt32.toNat_add, P.modulus32_toNat, Nat.mod_eq_of_lt hsum_lt]
    have hyle : y.val ≤ x.val + P.modulus32 := by
      rw [UInt32.le_iff_toNat_le, hsum_eq]
      have := y.property; omega
    simp only [sub, hyx, ↓reduceDIte]
    rw [UInt32.toNat_sub_of_le _ _ hyle, hsum_eq]
    rw [Nat.cast_sub (by
      rw [UInt32.le_iff_toNat_le, hsum_eq] at hyle
      exact hyle)]
    rw [Nat.cast_add, ZMod.natCast_self]
    ring

/-- Fast negation agrees with negation in the canonical field. -/
@[simp]
theorem toField_neg (x : FastField modulus) : toField (-x) = -toField x := by
  rw [toField_eq_val_toNat_cast_mul_inv, toField_eq_val_toNat_cast_mul_inv (x := x)]
  simp only [neg_def]
  by_cases hx : x.val = 0
  · simp only [neg, hx, ↓reduceDIte, zero]
    have hxNat := congrArg UInt32.toNat hx
    simp_all
  · have hle : x.val ≤ P.modulus32 := by
      rw [UInt32.le_iff_toNat_le, P.modulus32_toNat]
      exact Nat.le_of_lt x.property
    simp only [neg, hx, ↓reduceDIte]
    rw [UInt32.toNat_sub_of_le _ _ hle, P.modulus32_toNat]
    rw [Nat.cast_sub (by
      rw [UInt32.le_iff_toNat_le, P.modulus32_toNat] at hle
      exact hle)]
    rw [ZMod.natCast_self]
    ring

/-- Fast multiplication agrees with multiplication in the canonical field. -/
private theorem mul_val_toNat_cast (x y : FastField modulus) :
  ((mul x y).val.toNat : ZMod modulus) =
    (x.val.toNat : ZMod modulus) * (y.val.toNat : ZMod modulus) *
      ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ := by
  have hb : (x.val.toUInt64 * y.val.toUInt64).toNat < modulus * 2 ^ 32 := by
    simp only [UInt64.toNat_mul, UInt32.toNat_toUInt64]
    have hprod : x.val.toNat * y.val.toNat < 2 ^ 64 := by
      nlinarith [x.property, y.property, P.modulus_sq_lt_two_pow_64]
    rw [Nat.mod_eq_of_lt hprod]
    nlinarith [x.property, y.property, P.modulus_lt_two_pow_32, P.modulus_pos]
  rw [show ((mul x y).val.toNat : ZMod modulus)
        = ((x.val.toUInt64 * y.val.toUInt64).toNat : ZMod modulus)
            * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ from
      reduce_val_toNat_cast (P := P) (x := x.val.toUInt64 * y.val.toUInt64) hb]
  simp only [UInt64.toNat_mul, UInt32.toNat_toUInt64]
  have hprod : x.val.toNat * y.val.toNat < 2 ^ 64 := by
    nlinarith [x.property, y.property, P.modulus_sq_lt_two_pow_64]
  rw [Nat.mod_eq_of_lt hprod, Nat.cast_mul]

@[simp]
theorem toField_mul (x y : FastField modulus) : toField (x * y) = toField x * toField y := by
  rw [toField_eq_val_toNat_cast_mul_inv, toField_eq_val_toNat_cast_mul_inv (x := x),
    toField_eq_val_toNat_cast_mul_inv (x := y), mul_def, mul_val_toNat_cast]
  ring

/-- The unreduced 64-bit product of two Montgomery words, below `modulus ^ 2`. -/
@[inline]
def mulWide (x y : FastField modulus) : UInt64 := x.val.toUInt64 * y.val.toUInt64

theorem mulWide_toNat (x y : FastField modulus) :
    (mulWide x y).toNat = x.val.toNat * y.val.toNat := by
  simp only [mulWide, UInt64.toNat_mul, UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt (by nlinarith [x.property, y.property, P.modulus_sq_lt_two_pow_64])

theorem modulus64_shift_toNat : (P.modulus64 <<< 32).toNat = modulus * 2 ^ 32 := by
  rw [UInt64.toNat_shiftLeft, Mont32Field.modulus64_toNat,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftLeft_eq]
  have := P.modulus_lt_two_pow_31
  exact Nat.mod_eq_of_lt (by omega)

/-- Montgomery reduction for inputs below `2 * modulus * 2^32`, such as a sum of four products:
one conditional subtraction of `modulus * 2^32` brings them into `reduce`'s range. -/
@[inline]
def reduceWide (x : UInt64) (h : x.toNat < 2 * (modulus * 2 ^ 32)) : FastField modulus :=
  let pShift := P.modulus64 <<< 32
  let y := if x < pShift then x else x - pShift
  reduce y (by
    dsimp only [y, pShift]
    split
    · rename_i hx
      rwa [UInt64.lt_iff_toNat_lt, modulus64_shift_toNat] at hx
    · rename_i hx
      rw [UInt64.lt_iff_toNat_lt, modulus64_shift_toNat] at hx
      rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, modulus64_shift_toNat]; omega), modulus64_shift_toNat]
      omega)

private theorem reduceWide_val_toNat_cast {x : UInt64} (h : x.toNat < 2 * (modulus * 2 ^ 32)) :
    ((reduceWide x h).val.toNat : ZMod modulus) =
      (x.toNat : ZMod modulus) * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ := by
  rw [reduceWide, reduce_val_toNat_cast]
  split
  · rfl
  · rename_i hx
    rw [UInt64.lt_iff_toNat_lt, modulus64_shift_toNat] at hx
    rw [UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, modulus64_shift_toNat]; omega), modulus64_shift_toNat,
      Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self, zero_mul, sub_zero]

theorem val_mul_val_lt (x y : FastField modulus) :
    x.val.toNat * y.val.toNat < modulus * modulus :=
  Nat.mul_lt_mul'' x.property y.property

/-- A sum of four products with a single Montgomery reduction. -/
@[inline]
def mulAdd4 (a b c d e f g k : FastField modulus) : FastField modulus :=
  reduceWide (mulWide a b + mulWide c d + mulWide e f + mulWide g k) (by
    have := P.modulus_lt_two_pow_31
    have h1 := mulWide_toNat a b; have h2 := mulWide_toNat c d
    have h3 := mulWide_toNat e f; have h4 := mulWide_toNat g k
    have b1 := val_mul_val_lt a b
    have b2 := val_mul_val_lt c d
    have b3 := val_mul_val_lt e f
    have b4 := val_mul_val_lt g k
    have hm : modulus * modulus * 4 ≤ 2 * (modulus * 2 ^ 32) := by nlinarith
    simp only [UInt64.toNat_add, h1, h2, h3, h4]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega)

@[simp]
theorem toField_mulAdd4 (a b c d e f g k : FastField modulus) :
    toField (mulAdd4 a b c d e f g k) =
      toField a * toField b + toField c * toField d + toField e * toField f +
        toField g * toField k := by
  have := P.modulus_lt_two_pow_31
  have b1 := val_mul_val_lt a b
  have b2 := val_mul_val_lt c d
  have b3 := val_mul_val_lt e f
  have b4 := val_mul_val_lt g k
  have hm : modulus * modulus * 4 < 2 ^ 64 := by nlinarith
  rw [toField_eq_val_toNat_cast_mul_inv, mulAdd4, reduceWide_val_toNat_cast]
  simp only [UInt64.toNat_add, mulWide_toNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, val_toNat_cast_eq_toField_mul (x := a), val_toNat_cast_eq_toField_mul (x := b),
    val_toNat_cast_eq_toField_mul (x := c), val_toNat_cast_eq_toField_mul (x := d),
    val_toNat_cast_eq_toField_mul (x := e), val_toNat_cast_eq_toField_mul (x := f),
    val_toNat_cast_eq_toField_mul (x := g), val_toNat_cast_eq_toField_mul (x := k)]
  have hR := P.two_pow_32_ne_zero
  generalize ((2 ^ 32 : ℕ) : ZMod modulus) = R at hR ⊢
  field_simp

/-- `mulAdd4` is the sum of the four products. -/
theorem mulAdd4_eq (a b c d e f g k : FastField modulus) :
    mulAdd4 a b c d e f g k = a * b + c * d + e * f + g * k :=
  toField_injective (by simp only [toField_mulAdd4, toField_add, toField_mul])

/-- `x - y` shifted by `modulus * 2^32` when `x < y`. -/
@[inline]
def subShift (x y : UInt64) : UInt64 :=
  if y ≤ x then x - y else x + ((P.modulus64 <<< 32) - y)

private theorem subShift_spec {x y : UInt64} {B : ℕ}
    (hx : x.toNat < B) (hy : y.toNat ≤ modulus * 2 ^ 32)
    (hB : modulus * 2 ^ 32 ≤ B) (hB64 : B ≤ 2 ^ 64) :
    (subShift (modulus := modulus) x y).toNat < B ∧
      ((subShift (modulus := modulus) x y).toNat : ZMod modulus) =
        (x.toNat : ZMod modulus) - y.toNat := by
  unfold subShift
  split
  · rename_i h
    have hle : y.toNat ≤ x.toNat := by rwa [← UInt64.le_iff_toNat_le]
    rw [UInt64.toNat_sub_of_le _ _ h, Nat.cast_sub hle]
    exact ⟨by omega, rfl⟩
  · rename_i h
    have hlt : x.toNat < y.toNat := by rw [UInt64.le_iff_toNat_le] at h; omega
    have hle : y ≤ P.modulus64 <<< 32 := by
      rw [UInt64.le_iff_toNat_le, modulus64_shift_toNat]; exact hy
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ hle, modulus64_shift_toNat,
      Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_add, Nat.cast_sub hy, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
    ring

private theorem mulWideSum2_toNat (a b c d : FastField modulus) :
    (mulWide a b + mulWide c d).toNat =
      a.val.toNat * b.val.toNat + c.val.toNat * d.val.toNat := by
  have := P.modulus_lt_two_pow_31
  have hb1 := val_mul_val_lt a b; have hb2 := val_mul_val_lt c d
  have hm : modulus * modulus * 2 < 2 ^ 64 := by nlinarith
  rw [UInt64.toNat_add, mulWide_toNat, mulWide_toNat, Nat.mod_eq_of_lt (by omega)]

private theorem mulWideSum4_toNat (a1 b1 a2 b2 a3 b3 a4 b4 : FastField modulus) :
    (mulWide a1 b1 + mulWide a2 b2 + mulWide a3 b3 + mulWide a4 b4).toNat =
      a1.val.toNat * b1.val.toNat + a2.val.toNat * b2.val.toNat +
        a3.val.toNat * b3.val.toNat + a4.val.toNat * b4.val.toNat := by
  have := P.modulus_lt_two_pow_31
  have hb1 := val_mul_val_lt a1 b1; have hb2 := val_mul_val_lt a2 b2
  have hb3 := val_mul_val_lt a3 b3; have hb4 := val_mul_val_lt a4 b4
  have hm : modulus * modulus * 4 < 2 ^ 64 := by nlinarith
  simp only [UInt64.toNat_add, mulWide_toNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Difference of two products `a * b - c * d` with a single Montgomery reduction. -/
@[inline]
def mulSub2 (a b c d : FastField modulus) : FastField modulus :=
  reduce (subShift (modulus := modulus) (mulWide a b) (mulWide c d)) (by
    have := P.modulus_lt_two_pow_31
    have b1 := val_mul_val_lt a b; have b2 := val_mul_val_lt c d
    have hm : modulus * modulus ≤ modulus * 2 ^ 32 := by nlinarith
    exact (subShift_spec (modulus := modulus)
      (by rw [mulWide_toNat]; omega) (by rw [mulWide_toNat]; omega) le_rfl (by omega)).1)

@[simp]
theorem toField_mulSub2 (a b c d : FastField modulus) :
    toField (mulSub2 a b c d) = toField a * toField b - toField c * toField d := by
  have := P.modulus_lt_two_pow_31
  have b1 := val_mul_val_lt a b; have b2 := val_mul_val_lt c d
  have hm : modulus * modulus ≤ modulus * 2 ^ 32 := by nlinarith
  have hR := P.two_pow_32_ne_zero
  rw [toField_eq_val_toNat_cast_mul_inv, mulSub2, reduce_val_toNat_cast,
    (subShift_spec (modulus := modulus)
      (by rw [mulWide_toNat]; omega) (by rw [mulWide_toNat]; omega) le_rfl (by omega)).2,
    mulWide_toNat, mulWide_toNat, Nat.cast_mul, Nat.cast_mul,
    val_toNat_cast_eq_toField_mul (x := a), val_toNat_cast_eq_toField_mul (x := b),
    val_toNat_cast_eq_toField_mul (x := c), val_toNat_cast_eq_toField_mul (x := d)]
  generalize ((2 ^ 32 : ℕ) : ZMod modulus) = R at hR ⊢
  field_simp

/-- `mulSub2` is the difference of the two products. -/
theorem mulSub2_eq (a b c d : FastField modulus) :
    mulSub2 a b c d = a * b - c * d :=
  toField_injective (by simp only [toField_mulSub2, toField_sub, toField_mul])

/-- `a1*b1 + a2*b2 + a3*b3 + a4*b4 - c1*d1 - c2*d2` with a single Montgomery reduction. -/
@[inline]
def mulAdd4Sub2 (a1 b1 a2 b2 a3 b3 a4 b4 c1 d1 c2 d2 : FastField modulus) :
    FastField modulus :=
  let pos := mulWide a1 b1 + mulWide a2 b2 + mulWide a3 b3 + mulWide a4 b4
  let neg := mulWide c1 d1 + mulWide c2 d2
  reduceWide (subShift (modulus := modulus) pos neg) (by
    have := P.modulus_lt_two_pow_31
    have hb1 := val_mul_val_lt a1 b1; have hb2 := val_mul_val_lt a2 b2
    have hb3 := val_mul_val_lt a3 b3; have hb4 := val_mul_val_lt a4 b4
    have hb5 := val_mul_val_lt c1 d1; have hb6 := val_mul_val_lt c2 d2
    have hm4 : modulus * modulus * 4 ≤ 2 * (modulus * 2 ^ 32) := by nlinarith
    exact (subShift_spec (modulus := modulus)
      (by rw [mulWideSum4_toNat]; omega) (by rw [mulWideSum2_toNat]; omega)
      (by omega) (by omega)).1)

@[simp]
theorem toField_mulAdd4Sub2 (a1 b1 a2 b2 a3 b3 a4 b4 c1 d1 c2 d2 : FastField modulus) :
    toField (mulAdd4Sub2 a1 b1 a2 b2 a3 b3 a4 b4 c1 d1 c2 d2) =
      toField a1 * toField b1 + toField a2 * toField b2 + toField a3 * toField b3 +
        toField a4 * toField b4 - toField c1 * toField d1 - toField c2 * toField d2 := by
  have := P.modulus_lt_two_pow_31
  have hb1 := val_mul_val_lt a1 b1; have hb2 := val_mul_val_lt a2 b2
  have hb3 := val_mul_val_lt a3 b3; have hb4 := val_mul_val_lt a4 b4
  have hb5 := val_mul_val_lt c1 d1; have hb6 := val_mul_val_lt c2 d2
  have hm4 : modulus * modulus * 4 ≤ 2 * (modulus * 2 ^ 32) := by nlinarith
  have hR := P.two_pow_32_ne_zero
  rw [toField_eq_val_toNat_cast_mul_inv, mulAdd4Sub2, reduceWide_val_toNat_cast,
    (subShift_spec (modulus := modulus) (B := 2 * (modulus * 2 ^ 32))
      (by rw [mulWideSum4_toNat]; omega) (by rw [mulWideSum2_toNat]; omega)
      (by omega) (by omega)).2,
    mulWideSum4_toNat, mulWideSum2_toNat]
  simp only [Nat.cast_add, Nat.cast_mul,
    val_toNat_cast_eq_toField_mul (x := a1), val_toNat_cast_eq_toField_mul (x := b1),
    val_toNat_cast_eq_toField_mul (x := a2), val_toNat_cast_eq_toField_mul (x := b2),
    val_toNat_cast_eq_toField_mul (x := a3), val_toNat_cast_eq_toField_mul (x := b3),
    val_toNat_cast_eq_toField_mul (x := a4), val_toNat_cast_eq_toField_mul (x := b4),
    val_toNat_cast_eq_toField_mul (x := c1), val_toNat_cast_eq_toField_mul (x := d1),
    val_toNat_cast_eq_toField_mul (x := c2), val_toNat_cast_eq_toField_mul (x := d2)]
  generalize ((2 ^ 32 : ℕ) : ZMod modulus) = R at hR ⊢
  field_simp
  ring

/-- `mulAdd4Sub2` equals `a1*b1 + a2*b2 + a3*b3 + a4*b4 - c1*d1 - c2*d2`. -/
theorem mulAdd4Sub2_eq (a1 b1 a2 b2 a3 b3 a4 b4 c1 d1 c2 d2 : FastField modulus) :
    mulAdd4Sub2 a1 b1 a2 b2 a3 b3 a4 b4 c1 d1 c2 d2 =
      a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4 - c1 * d1 - c2 * d2 :=
  toField_injective (by simp only [toField_mulAdd4Sub2, toField_add, toField_sub, toField_mul])

/-- Add a product below `modulus * 2^32` to an accumulator below `modulus * 2^32`, keeping it
there with one conditional subtraction of `modulus * 2^32`: a dot product reduces only once. -/
@[inline]
def accumulate (modulus : ℕ) [P : Mont32Field modulus] (acc prod : UInt64) : UInt64 :=
  let s := acc + prod
  if s < P.modulus64 <<< 32 then s else s - P.modulus64 <<< 32

private theorem accumulate_spec {acc prod : UInt64} (ha : acc.toNat < modulus * 2 ^ 32)
    (hp : prod.toNat < modulus * 2 ^ 32) :
    (accumulate modulus acc prod).toNat < modulus * 2 ^ 32 ∧
      ((accumulate modulus acc prod).toNat : ZMod modulus) = acc.toNat + prod.toNat := by
  have := P.modulus_lt_two_pow_31
  have hs : (acc + prod).toNat = acc.toNat + prod.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  unfold accumulate
  dsimp only
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, modulus64_shift_toNat, hs] at h
    exact ⟨by rw [hs]; exact h, by rw [hs, Nat.cast_add]⟩
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt, modulus64_shift_toNat, hs] at h
    rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, modulus64_shift_toNat, hs]; omega),
      modulus64_shift_toNat, hs]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub (by omega), Nat.cast_mul, ZMod.natCast_self, zero_mul, sub_zero,
      Nat.cast_add]

theorem accumulate_lt {acc prod : UInt64} (ha : acc.toNat < modulus * 2 ^ 32)
    (hp : prod.toNat < modulus * 2 ^ 32) : (accumulate modulus acc prod).toNat < modulus * 2 ^ 32 :=
  (accumulate_spec ha hp).1

theorem accumulate_cast {acc prod : UInt64} (ha : acc.toNat < modulus * 2 ^ 32)
    (hp : prod.toNat < modulus * 2 ^ 32) :
    ((accumulate modulus acc prod).toNat : ZMod modulus) = acc.toNat + prod.toNat :=
  (accumulate_spec ha hp).2

/-- The product of any word and a residue fits an accumulator. -/
theorem word_mul_val_lt (e : UInt32) (x : FastField modulus) :
    (e.toUInt64 * x.val.toUInt64).toNat < modulus * 2 ^ 32 := by
  have he := e.toNat_lt
  have hx := x.property
  have := P.modulus_lt_two_pow_31
  rw [UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
    Nat.mod_eq_of_lt (by nlinarith)]
  rw [Nat.mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le hx (by omega) (by omega)

/-- The residue a raw 32-bit Montgomery word stands for; words from the modulus up wrap. -/
@[inline]
def ofWordMod (x : UInt32) : FastField modulus :=
  ⟨x % P.modulus32, by
    rw [UInt32.toNat_mod, Mont32Field.modulus32_toNat]; exact Nat.mod_lt _ P.modulus_pos⟩

theorem toField_ofWordMod (x : UInt32) :
    toField (ofWordMod x : FastField modulus) =
      (x.toNat : ZMod modulus) * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ := by
  rw [toField_eq_val_toNat_cast_mul_inv]
  simp only [ofWordMod, UInt32.toNat_mod, Mont32Field.modulus32_toNat, ZMod.natCast_mod]

/-- A residue's word is its value times `2^32`. -/
theorem val_toNat_cast (x : FastField modulus) :
    (x.val.toNat : ZMod modulus) = toField x * ((2 ^ 32 : ℕ) : ZMod modulus) :=
  val_toNat_cast_eq_toField_mul

/-- Reducing a sum of products of words gives the sum of products of their residues. -/
theorem toField_reduce (x : UInt64) (h : x.toNat < modulus * 2 ^ 32) :
    toField (reduce x h) =
      (x.toNat : ZMod modulus) * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ *
        ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ := by
  rw [toField_eq_val_toNat_cast_mul_inv, reduce_val_toNat_cast]

/-- A lazy dot-product accumulator: a 64-bit word below `modulus * 2^32`. -/
abbrev LazyAcc (modulus : ℕ) [Mont32Field modulus] : Type :=
  { a : UInt64 // a.toNat < modulus * 2 ^ 32 }

namespace LazyAcc

/-- The empty sum. -/
@[inline] def zero : LazyAcc modulus := ⟨0, by simp⟩

/-- Accumulate the product of a raw word and a residue. -/
@[inline] def add (a : LazyAcc modulus) (e : UInt32) (x : FastField modulus) : LazyAcc modulus :=
  ⟨accumulate modulus a.val (e.toUInt64 * x.val.toUInt64),
    accumulate_lt a.property (word_mul_val_lt e x)⟩

/-- The residue of the accumulated sum, with one Montgomery reduction. -/
@[inline] def result (a : LazyAcc modulus) : FastField modulus := reduce a.val a.property

/-- The sum accumulated so far. -/
def value (a : LazyAcc modulus) : ZMod modulus :=
  (a.val.toNat : ZMod modulus) * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹ * ((2 ^ 32 : ℕ) : ZMod modulus)⁻¹

@[simp] theorem value_zero : value (zero : LazyAcc modulus) = 0 := by
  simp only [value, zero, UInt64.toNat_zero, Nat.cast_zero, zero_mul]

@[simp] theorem value_add (a : LazyAcc modulus) (e : UInt32) (x : FastField modulus) :
    value (a.add e x) = value a + toField (ofWordMod e : FastField modulus) * toField x := by
  have hR := P.two_pow_32_ne_zero
  simp only [value, add]
  rw [accumulate_cast a.property (word_mul_val_lt e x), toField_ofWordMod,
    toField_eq_val_toNat_cast_mul_inv (x := x), UInt64.toNat_mul, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (by
      have := e.toNat_lt; have := x.property; have := P.modulus_lt_two_pow_31; nlinarith)]
  push_cast
  ring

@[simp] theorem toField_result (a : LazyAcc modulus) : toField a.result = value a :=
  toField_reduce a.val a.property

end LazyAcc

private theorem mul_assoc (x y z : FastField modulus) : (x * y) * z = x * (y * z) := by
  apply toField_injective
  rw [toField_mul, toField_mul, toField_mul, toField_mul]
  ring

private theorem pow_succ_field (x : FastField modulus) (n : ℕ) : pow x (n + 1) = pow x n * x := by
  unfold pow
  let : Semigroup (FastField modulus) := { mul, mul_assoc }
  exact npowBinRec_succ n x

/-- Fast squaring agrees with multiplication by itself in the canonical field. -/
@[simp]
theorem toField_square (x : FastField modulus) : toField (square x) = toField x * toField x := by
  simp only [square_def, toField_mul]

/-- Fast natural-power computation agrees with powers in the canonical field. -/
@[simp]
theorem toField_pow (x : FastField modulus) (n : ℕ) : toField (pow x n) = toField x ^ n := by
  induction n with
  | zero =>
      unfold pow
      rw [npowBinRec_zero]
      rw [toField_one]
      simp
  | succ n ih =>
      rw [pow_succ_field, toField_mul, ih, _root_.pow_succ]

/-- Fermat-style inversion in `ZMod modulus`. -/
private theorem inv_eq_pow {a : ZMod modulus} (ha : a ≠ 0) :
    a⁻¹ = a ^ (modulus - 2) := by
  have hcard : Fintype.card (ZMod modulus) = modulus := ZMod.card modulus
  have h1 : a ^ (modulus - 1) = 1 := by
    have h := FiniteField.pow_card_sub_one_eq_one a ha
    rw [hcard] at h; exact h
  have hmul : a * a ^ (modulus - 2) = 1 := by
    rw [← pow_succ']; show a ^ (modulus - 2 + 1) = 1
    have : modulus - 2 + 1 = modulus - 1 := by
      have := P.two_lt_modulus; omega
    rw [this]; exact h1
  exact (eq_inv_of_mul_eq_one_left (by rwa [mul_comm])).symm

/-- Fast inversion agrees with inversion in the canonical field. -/
@[simp]
theorem toField_inv (x : FastField modulus) : toField x⁻¹ = (toField x)⁻¹ := by
  simp only [inv_def, inv, toField_pow]
  by_cases hx : toField x = 0
  · rw [hx, inv_zero, zero_pow]
    have := P.two_lt_modulus
    omega
  · rw [inv_eq_pow hx]

/-- Fast division agrees with division in the canonical field. -/
@[simp]
theorem toField_div (x y : FastField modulus) : toField (x / y) = toField x / toField y := by
  simp only [div_def, toField_mul, toField_inv]
  rfl

/-- Natural casts into fast form agree with natural casts into the canonical field. -/
@[simp]
theorem toField_natCast (n : ℕ) : toField (n : FastField modulus) = (n : ZMod modulus) := by
  change toField (ofNat modulus n) = (n : ZMod modulus)
  rw [ofNat, toField_ofCanonicalNat, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq _ _

/-- Integer casts into fast form agree with integer casts into the canonical field. -/
@[simp]
theorem toField_intCast (n : Int) : toField (n : FastField modulus) = (n : ZMod modulus) := by
  change toField (ofField n) = (n : ZMod modulus)
  rw [toField_ofField]

/-- Natural scalar multiplication is preserved by `toField`. -/
@[simp]
theorem toField_nsmul (n : ℕ) (x : FastField modulus) : toField (n • x) = n • toField x := by
  change toField ((n : FastField modulus) * x) = n • toField x
  rw [toField_mul, toField_natCast, nsmul_eq_mul]

/-- Integer scalar multiplication is preserved by `toField`. -/
@[simp]
theorem toField_zsmul (n : Int) (x : FastField modulus) : toField (n • x) = n • toField x := by
  change toField ((n : FastField modulus) * x) = n • toField x
  rw [toField_mul, toField_intCast, zsmul_eq_mul]

/-- `pow` is the `Pow` instance's power. -/
theorem pow_eq_npow (x : FastField modulus) (n : ℕ) : pow x n = x ^ n := rfl

/-- Natural powers through the `Pow` instance are preserved by `toField`. -/
@[simp]
theorem toField_npow (x : FastField modulus) (n : ℕ) : toField (x ^ n) = toField x ^ n := by
  change toField (pow x n) = toField x ^ n
  rw [toField_pow]

/-- Integer powers through the `Pow` instance are preserved by `toField`. -/
@[simp]
theorem toField_zpow (x : FastField modulus) (n : Int) : toField (x ^ n) = toField x ^ n := by
  cases n with
  | ofNat n =>
      change toField (pow x n) = toField x ^ (Int.ofNat n)
      rw [toField_pow]
      exact (zpow_natCast (toField x) n).symm
  | negSucc n =>
      change toField (pow (inv x) (n + 1)) = toField x ^ (Int.negSucc n)
      have hinv : toField (inv x) = (toField x)⁻¹ := by
        change toField x⁻¹ = (toField x)⁻¹
        rw [toField_inv]
      rw [toField_pow, hinv, zpow_negSucc, inv_pow]

/-- Nonnegative rational casts into fast form agree with canonical-field casts. -/
@[simp]
theorem toField_nnratCast (q : ℚ≥0) : toField (q : FastField modulus) = (q : ZMod modulus) := by
  change toField (ofField (q : ZMod modulus)) = (q : ZMod modulus)
  rw [toField_ofField]

/-- Rational casts into fast form agree with canonical-field casts. -/
@[simp]
theorem toField_ratCast (q : ℚ) : toField (q : FastField modulus) = (q : ZMod modulus) := by
  change toField (ofField (q : ZMod modulus)) = (q : ZMod modulus)
  rw [toField_ofField]

/-- Nonnegative rational scalar multiplication is preserved by `toField`. -/
@[simp]
theorem toField_nnqsmul (q : ℚ≥0) (x : FastField modulus) : toField (q • x) = q • toField x := by
  change toField (ofField (q • toField x)) = q • toField x
  rw [toField_ofField]

/-- Rational scalar multiplication is preserved by `toField`. -/
@[simp]
theorem toField_qsmul (q : ℚ) (x : FastField modulus) : toField (q • x) = q • toField x := by
  change toField (ofField (q • toField x)) = q • toField x
  rw [toField_ofField]

/-! ### Algebraic structure -/

/-- Ring equivalence between the fast Montgomery representation and the canonical field. -/
def ringEquiv (modulus : ℕ) [P : Mont32Field modulus] : FastField modulus ≃+* ZMod modulus where
  toFun := toField
  invFun := ofField
  left_inv := ofField_toField
  right_inv := toField_ofField
  map_add' := toField_add
  map_mul' := toField_mul

@[simp]
theorem ringEquiv_apply {x : FastField modulus} : ringEquiv modulus x = toField x := rfl

@[simp]
theorem ringEquiv_symm_apply {x : ZMod modulus} :
    (ringEquiv modulus).symm x = ofField x := rfl

/-- Field instance transferred from the canonical field through `toField`. -/
instance instField : _root_.Field (FastField modulus) := by
  apply toField_injective.field toField <;> simp

/-- A fast 32-bit-word field is non-binary. -/
instance instNonBinaryField : NonBinaryField (FastField modulus) where
  char_neq_2 := by
    intro h
    apply P.two_ne_zero
    calc
      _ = toField ((2 : ℕ) : FastField modulus) := (toField_natCast 2).symm
      _ = toField (0 : FastField modulus) := congrArg toField h
      _ = 0 := toField_zero

/-- `toField` commutes with finite sums. -/
theorem toField_sum {ι : Type*} (s : Finset ι) (f : ι → FastField modulus) :
    toField (∑ i ∈ s, f i) = ∑ i ∈ s, toField (f i) :=
  map_sum (ringEquiv modulus) f s

/-- The fast carrier is finite, enumerated through the canonical field. -/
instance instFintype : Fintype (FastField modulus) :=
  Fintype.ofEquiv _ (ringEquiv modulus).symm.toEquiv

/-- The fast carrier has `modulus` elements. -/
theorem card_fastField : Fintype.card (FastField modulus) = modulus := by
  rw [Fintype.card_congr (ringEquiv modulus).toEquiv, ZMod.card]

/-- The fast carrier has `modulus` elements, as a `Nat.card`. -/
theorem natCard_fastField : Nat.card (FastField modulus) = modulus := by
  rw [Nat.card_eq_fintype_card, card_fastField]

end

end Native32
end Montgomery
