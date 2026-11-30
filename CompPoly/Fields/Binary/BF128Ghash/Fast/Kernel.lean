/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

import all CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
public import CompPoly.Fields.Binary.Common.Word

/-!
# Correctness of the fast GHASH multiplication kernel

This module states the GHASH reduction on natural numbers (`ghashReduceNat`) and proves
that the two-limb kernel of `CompPoly.Fields.Binary.BF128Ghash.Fast.Defs` computes it:

* `FastBF128Ghash.toNat_reduce`: `FastBF128Ghash.reduce` reduces the 256-bit word given by its
  four limbs.
* `FastBF128Ghash.toNat_mul`: `FastBF128Ghash.mul` reduces the carry-less product of its
  operands.
* `FastBF128Ghash.toNat_ofNat`, `FastBF128Ghash.ofNat_toNat` and `FastBF128Ghash.toNat_add`
  describe the word maps and addition.

`ghashReduceNat` folds the high half twice by `X^7 + X^2 + X + 1`, as
`BF128Ghash.reduce_clMul` does on bit vectors. Both sides are rewritten to one
exclusive-or of shifted limbs. The proof uses only exclusive-or and shift identities, so
the module imports no polynomial ring.
-/

public section

namespace BF128Ghash.Fast

open BinaryField

/-! ### The reduction on natural numbers -/

/-- Multiplication of a binary polynomial by `X^7 + X^2 + X + 1`. -/
@[expose] def ghashFoldNat (h : ℕ) : ℕ := h ^^^ h <<< 1 ^^^ h <<< 2 ^^^ h <<< 7

/-- The GHASH reduction of a 256-bit word: fold the bits above 128 by
`X^128 = X^7 + X^2 + X + 1` twice, then keep the low 128 bits. -/
@[expose] def ghashReduceNat (W : ℕ) : ℕ :=
  let f1 := ghashFoldNat (W >>> 128) ^^^ W % 2 ^ 128
  (ghashFoldNat (f1 >>> 128) ^^^ f1 % 2 ^ 128) % 2 ^ 128

theorem ghashFoldNat_xor (a b : ℕ) :
    ghashFoldNat (a ^^^ b) = ghashFoldNat a ^^^ ghashFoldNat b := by
  simp only [ghashFoldNat, Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem ghashFoldNat_shiftLeft (a k : ℕ) : ghashFoldNat (a <<< k) = ghashFoldNat a <<< k := by
  simp only [ghashFoldNat, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.add_comm k]

private theorem shiftLeft_lt_two_pow {a m k : ℕ} (ha : a < 2 ^ m) : a <<< k < 2 ^ (m + k) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos k)

theorem ghashFoldNat_lt {a m : ℕ} (ha : a < 2 ^ m) : ghashFoldNat a < 2 ^ (m + 7) := by
  have hle : ∀ j ≤ 7, 2 ^ (m + j) ≤ 2 ^ (m + 7) := fun j hj ↦
    Nat.pow_le_pow_right (by omega) (by omega)
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ?_ ?_) ?_) ?_
  · exact Nat.lt_of_lt_of_le ha (hle 0 (by omega))
  · exact Nat.lt_of_lt_of_le (shiftLeft_lt_two_pow ha) (hle 1 (by omega))
  · exact Nat.lt_of_lt_of_le (shiftLeft_lt_two_pow ha) (hle 2 (by omega))
  · exact shiftLeft_lt_two_pow ha

/-- The low 64 bits of the fold of a word. -/
theorem ghashFoldNat_mod_two_pow_64 (a : ℕ) (ha : a < 2 ^ 64) :
    ghashFoldNat a % 2 ^ 64 = a ^^^ a <<< 1 % 2 ^ 64 ^^^ a <<< 2 % 2 ^ 64 ^^^ a <<< 7 % 2 ^ 64 := by
  simp only [ghashFoldNat, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt ha]

/-- The bits of the fold of a word above bit 64. -/
theorem ghashFoldNat_shiftRight_64 (a : ℕ) (ha : a < 2 ^ 64) :
    ghashFoldNat a >>> 64 = a >>> 63 ^^^ a >>> 62 ^^^ a >>> 57 := by
  simp only [ghashFoldNat, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_zero _ _ ha, Nat.zero_xor,
    shiftLeft_shiftRight_of_le _ _ _ (by omega : 1 ≤ 64),
    shiftLeft_shiftRight_of_le _ _ _ (by omega : 2 ≤ 64),
    shiftLeft_shiftRight_of_le _ _ _ (by omega : 7 ≤ 64)]

/-- A product with `X^7 + X^2 + X + 1`, written as `135`, is a fold. -/
theorem carryLessMulNat_135 {h : ℕ} (hh : h < 2 ^ 128) :
    carryLessMulNat h 135 128 = ghashFoldNat h := by
  rw [show (135 : ℕ) = 1 ^^^ 1 <<< 1 ^^^ 1 <<< 2 ^^^ 1 <<< 7 by decide]
  simp only [carryLessMulNat_xor_right, carryLessMulNat_shiftLeft_right,
    carryLessMulNat_one_right, Nat.mod_eq_of_lt hh, ghashFoldNat]

/-! ### The reduction kernel -/

/-- Both reductions, written as one exclusive-or of shifted limbs. -/
private def reduceClosedForm (a0 a1 a2 a3 : ℕ) : ℕ :=
  a0 ^^^ a1 <<< 64 ^^^ (ghashFoldNat a3 % 2 ^ 64) <<< 64 ^^^ ghashFoldNat a2 ^^^
    ghashFoldNat (ghashFoldNat a3 >>> 64)

private theorem ghashReduceNat_limbs {a0 a1 a2 a3 : ℕ} (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64)
    (h2 : a2 < 2 ^ 64) (h3 : a3 < 2 ^ 64) :
    ghashReduceNat (a0 ^^^ a1 <<< 64 ^^^ a2 <<< 128 ^^^ a3 <<< 192) =
      reduceClosedForm a0 a1 a2 a3 := by
  have hG2 : ghashFoldNat a2 < 2 ^ 71 := ghashFoldNat_lt h2
  have hG3 : ghashFoldNat a3 < 2 ^ 71 := ghashFoldNat_lt h3
  have hG3s : ghashFoldNat a3 >>> 64 < 2 ^ 7 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hG3)
  have hGG : ghashFoldNat (ghashFoldNat a3 >>> 64) < 2 ^ 14 := ghashFoldNat_lt hG3s
  have l0 : a0 < 2 ^ 128 := Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by omega) (by omega))
  have lG2 : ghashFoldNat a2 < 2 ^ 128 :=
    Nat.lt_of_lt_of_le hG2 (Nat.pow_le_pow_right (by omega) (by omega))
  have lGG : ghashFoldNat (ghashFoldNat a3 >>> 64) < 2 ^ 128 :=
    Nat.lt_of_lt_of_le hGG (Nat.pow_le_pow_right (by omega) (by omega))
  have hfs : ghashFoldNat a3 % 2 ^ 64 % 2 ^ 64 = ghashFoldNat a3 % 2 ^ 64 := Nat.mod_mod _ _
  simp only [ghashReduceNat, reduceClosedForm, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow,
    Nat.shiftRight_eq_zero _ _ l0, shiftLeft_shiftRight_of_le _ _ _ (by omega : 64 ≤ 128),
    Nat.shiftRight_eq_zero _ _ h1, Nat.shiftLeft_shiftRight,
    shiftLeft_shiftRight_of_ge _ _ _ (by omega : 128 ≤ 192),
    shiftLeft_mod_two_pow _ _ _ (by omega : 64 ≤ 128),
    shiftLeft_mod_two_pow_of_le _ _ _ (by omega : 128 ≤ 128),
    shiftLeft_mod_two_pow_of_le _ _ _ (by omega : 128 ≤ 192), Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt l0, Nat.zero_xor, Nat.xor_zero, ghashFoldNat_xor, ghashFoldNat_shiftLeft,
    Nat.shiftRight_eq_zero _ _ lG2, Nat.mod_eq_of_lt lG2, Nat.mod_eq_of_lt lGG, hfs]
  generalize ghashFoldNat (ghashFoldNat a3 >>> 64) = A
  generalize (ghashFoldNat a3 % 2 ^ 64) <<< 64 = B
  generalize a1 <<< 64 = C
  ac_rfl

/-- The low-limb fold step of `FastBF128Ghash.reduce`. -/
theorem toNat_foldLo (c w : UInt64) :
    (c ^^^ w ^^^ (w <<< 1) ^^^ (w <<< 2) ^^^ (w <<< 7)).toNat =
      c.toNat ^^^ ghashFoldNat w.toNat % 2 ^ 64 := by
  have hs1 : (1 : UInt64).toNat % 64 = 1 := rfl
  have hs2 : (2 : UInt64).toNat % 64 = 2 := rfl
  have hs7 : (7 : UInt64).toNat % 64 = 7 := rfl
  simp only [UInt64.toNat_xor, UInt64.toNat_shiftLeft, hs1, hs2, hs7,
    ghashFoldNat_mod_two_pow_64 _ w.toNat_lt, Nat.xor_assoc]

/-- The high-limb fold step of `FastBF128Ghash.reduce`. -/
theorem toNat_foldHi (c w : UInt64) :
    (c ^^^ (w >>> 63) ^^^ (w >>> 62) ^^^ (w >>> 57)).toNat =
      c.toNat ^^^ ghashFoldNat w.toNat >>> 64 := by
  have hs57 : (57 : UInt64).toNat % 64 = 57 := rfl
  have hs62 : (62 : UInt64).toNat % 64 = 62 := rfl
  have hs63 : (63 : UInt64).toNat % 64 = 63 := rfl
  simp only [UInt64.toNat_xor, UInt64.toNat_shiftRight, hs57, hs62, hs63,
    ghashFoldNat_shiftRight_64 _ w.toNat_lt, Nat.xor_assoc]

namespace FastBF128Ghash

theorem toNat_mk (lo hi : UInt64) : FastBF128Ghash.toNat ⟨lo, hi⟩ = lo.toNat ^^^ hi.toNat <<< 64 :=
  add_mul_two_pow_eq_xor _ lo.toNat_lt

theorem toNat_eq_xor (v : FastBF128Ghash) : v.toNat = v.lo.toNat ^^^ v.hi.toNat <<< 64 :=
  toNat_mk v.lo v.hi

/-- `FastBF128Ghash.reduce` computes the GHASH reduction of the word given by its limbs. -/
theorem toNat_reduce (w0 w1 w2 w3 : UInt64) :
    (FastBF128Ghash.reduce w0 w1 w2 w3).toNat =
      ghashReduceNat (w0.toNat ^^^ w1.toNat <<< 64 ^^^ w2.toNat <<< 128 ^^^ w3.toNat <<< 192) := by
  rw [ghashReduceNat_limbs w0.toNat_lt w1.toNat_lt w2.toNat_lt w3.toNat_lt]
  simp only [FastBF128Ghash.reduce, toNat_mk, toNat_foldLo, toNat_foldHi, Nat.shiftLeft_xor_distrib,
    reduceClosedForm]
  generalize hg : ghashFoldNat (w2.toNat ^^^ ghashFoldNat w3.toNat >>> 64) = g
  rw [ghashFoldNat_xor] at hg
  rw [← Nat.mod_two_pow_xor_shiftRight_shiftLeft g 64] at hg
  generalize ghashFoldNat (ghashFoldNat w3.toNat >>> 64) = A at hg ⊢
  generalize (ghashFoldNat w3.toNat % 2 ^ 64) <<< 64 = B
  generalize ghashFoldNat w2.toNat = C at hg ⊢
  generalize w1.toNat <<< 64 = D
  generalize g % 2 ^ 64 = E at hg ⊢
  generalize (g >>> 64) <<< 64 = F at hg ⊢
  rw [Nat.xor_assoc _ C A, hg]
  ac_rfl

end FastBF128Ghash

/-! ### Karatsuba -/

/-- The carry-less product of two-limb operands, by limbs. -/
theorem carryLessMulNat_limbs {x0 x1 y0 y1 : ℕ} (hx0 : x0 < 2 ^ 64) :
    carryLessMulNat (x0 ^^^ x1 <<< 64) (y0 ^^^ y1 <<< 64) 128 =
      carryLessMulNat x0 y0 64 ^^^
        (carryLessMulNat x0 y1 64 ^^^ carryLessMulNat x1 y0 64) <<< 64 ^^^
          carryLessMulNat x1 y1 64 <<< 128 := by
  have hshift := carryLessMulNat_shiftLeft_left x1 (y0 ^^^ y1 <<< 64) 64 64
  simp only [Nat.reduceAdd] at hshift
  rw [carryLessMulNat_xor_left, carryLessMulNat_of_lt _ _ hx0 (by omega : 64 ≤ 128), hshift]
  simp only [carryLessMulNat_xor_right, carryLessMulNat_shiftLeft_right,
    Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.reduceAdd]
  generalize carryLessMulNat x0 y0 64 = A
  generalize carryLessMulNat x0 y1 64 <<< 64 = B
  generalize carryLessMulNat x1 y0 64 <<< 64 = C
  generalize carryLessMulNat x1 y1 64 <<< 128 = D
  ac_rfl

/-- The middle Karatsuba product, with the outer products cancelled. -/
theorem carryLessMulNat_middle (x0 x1 y0 y1 : ℕ) :
    carryLessMulNat (x0 ^^^ x1) (y0 ^^^ y1) 64 ^^^ carryLessMulNat x0 y0 64 ^^^
        carryLessMulNat x1 y1 64 =
      carryLessMulNat x0 y1 64 ^^^ carryLessMulNat x1 y0 64 := by
  simp only [carryLessMulNat_xor_left, carryLessMulNat_xor_right]
  generalize carryLessMulNat x0 y0 64 = A
  generalize carryLessMulNat x0 y1 64 = B
  generalize carryLessMulNat x1 y0 64 = C
  generalize carryLessMulNat x1 y1 64 = D
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp only [Nat.testBit_xor]
  cases A.testBit i <;> cases B.testBit i <;> cases C.testBit i <;> cases D.testBit i <;> rfl

private theorem mod_xor_mod_xor_mod (p q r : ℕ) :
    p % 2 ^ 64 ^^^ q % 2 ^ 64 ^^^ r % 2 ^ 64 = (p ^^^ q ^^^ r) % 2 ^ 64 := by
  simp only [Nat.xor_mod_two_pow]

private theorem shiftRight_xor_shiftRight_xor_shiftRight (p q r : ℕ) :
    p >>> 64 ^^^ q >>> 64 ^^^ r >>> 64 = (p ^^^ q ^^^ r) >>> 64 := by
  simp only [Nat.shiftRight_xor_distrib]

/-- Reassembling the limbs of the Karatsuba products. -/
private theorem karatsuba_limbs (p0 m p1 : ℕ) :
    p0 % 2 ^ 64 ^^^ (p0 >>> 64 ^^^ m % 2 ^ 64) <<< 64 ^^^ (p1 % 2 ^ 64 ^^^ m >>> 64) <<< 128 ^^^
        (p1 >>> 64) <<< 192 =
      p0 ^^^ m <<< 64 ^^^ p1 <<< 128 := by
  conv_rhs => rw [← Nat.mod_two_pow_xor_shiftRight_shiftLeft p0 64,
    ← Nat.mod_two_pow_xor_shiftRight_shiftLeft m 64,
    ← Nat.mod_two_pow_xor_shiftRight_shiftLeft p1 64]
  simp only [Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add, Nat.reduceAdd]
  generalize p0 % 2 ^ 64 = A
  generalize (p0 >>> 64) <<< 64 = B
  generalize (m % 2 ^ 64) <<< 64 = C
  generalize (m >>> 64) <<< 128 = D
  generalize (p1 % 2 ^ 64) <<< 128 = E
  generalize (p1 >>> 64) <<< 192 = F
  ac_rfl

/-! ### The product and the words -/

namespace FastBF128Ghash

/-- `FastBF128Ghash.mul` computes the GHASH reduction of the carry-less product. -/
theorem toNat_mul (a b : FastBF128Ghash) :
    (FastBF128Ghash.mul a b).toNat = ghashReduceNat (carryLessMulNat a.toNat b.toNat 128) := by
  rw [toNat_eq_xor a, toNat_eq_xor b, carryLessMulNat_limbs a.lo.toNat_lt]
  simp only [FastBF128Ghash.mul, toNat_reduce, ← BinaryField.rev64_xor, UInt64.toNat_xor,
    BinaryField.toNat_bmul64, BinaryField.toNat_bmul64Hi, mod_xor_mod_xor_mod,
    shiftRight_xor_shiftRight_xor_shiftRight, carryLessMulNat_middle, karatsuba_limbs]

theorem toNat_lt (v : FastBF128Ghash) : v.toNat < 2 ^ 128 := by
  unfold FastBF128Ghash.toNat
  have hlo := v.lo.toNat_lt
  have hhi := v.hi.toNat_lt
  omega

theorem toNat_ofNat (n : ℕ) : (ofNat n).toNat = n % 2 ^ 128 := by
  simp only [ofNat, FastBF128Ghash.toNat, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

theorem ofNat_toNat (v : FastBF128Ghash) : ofNat v.toNat = v := by
  obtain ⟨lo, hi⟩ := v
  simp only [ofNat, FastBF128Ghash.toNat, Nat.shiftRight_eq_div_pow, FastBF128Ghash.mk.injEq]
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  constructor
  · rw [← UInt64.toNat_inj, UInt64.toNat_ofNat']
    omega
  · rw [← UInt64.toNat_inj, UInt64.toNat_ofNat']
    omega

theorem toNat_injective : Function.Injective FastBF128Ghash.toNat := fun a b h ↦ by
  rw [← ofNat_toNat a, h, ofNat_toNat]

/-- Addition is exclusive-or of the words. -/
theorem toNat_add (a b : FastBF128Ghash) : (add a b).toNat = a.toNat ^^^ b.toNat := by
  rw [toNat_eq_xor (add a b), toNat_eq_xor a, toNat_eq_xor b]
  show (a.lo ^^^ b.lo).toNat ^^^ (a.hi ^^^ b.hi).toNat <<< 64 = _
  rw [UInt64.toNat_xor, UInt64.toNat_xor, Nat.shiftLeft_xor_distrib]
  generalize a.lo.toNat = A
  generalize b.lo.toNat = B
  generalize a.hi.toNat <<< 64 = C
  generalize b.hi.toNat <<< 64 = D
  ac_rfl

end FastBF128Ghash

end BF128Ghash.Fast
