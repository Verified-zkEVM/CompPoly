/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

import all CompPoly.Fields.Binary.BF64.Fast.Defs
public import CompPoly.Fields.Binary.BF64.Fast.Defs
public import CompPoly.Fields.Binary.Common.Word

/-!
# Correctness of the fast `GF(2^64)` kernel

This module states the reduction modulo `X^64 + X^4 + X^3 + X + 1` on natural numbers
(`bf64ReduceNat`) and proves that the word kernel of `CompPoly.Fields.Binary.BF64.Fast.Defs`
computes it:

* `BF64.Fast.toNat_reduce`: `reduce lo hi` reduces the 128-bit word `lo + hi X^64`.
* `BF64.Fast.toNat_mul`: `mul a b` reduces the carry-less product of `a` and `b`.
* `BF64.Fast.toNat_square`: `square a` reduces the carry-less square of `a`, so
  `BF64.Fast.square_eq_mul` holds.

`bf64ReduceNat` folds the high half twice by `X^4 + X^3 + X + 1`, as `BF64.reduce` does on bit
vectors. The proofs use only exclusive-or and shift identities, so the module imports no
polynomial ring.
-/

public section

namespace BF64.Fast

open BinaryField

/-! ### The reduction on natural numbers -/

/-- Multiplication of a binary polynomial by `X^4 + X^3 + X + 1`. -/
@[expose] def bf64FoldNat (h : ℕ) : ℕ := h ^^^ h <<< 1 ^^^ h <<< 3 ^^^ h <<< 4

/-- The reduction of a 128-bit word modulo `X^64 + X^4 + X^3 + X + 1`: fold the bits above 64
by `X^64 = X^4 + X^3 + X + 1` twice, then keep the low 64 bits. -/
@[expose] def bf64ReduceNat (W : ℕ) : ℕ :=
  let f1 := bf64FoldNat (W >>> 64) ^^^ W % 2 ^ 64
  (bf64FoldNat (f1 >>> 64) ^^^ f1 % 2 ^ 64) % 2 ^ 64

private theorem shiftLeft_lt_two_pow {a m k : ℕ} (ha : a < 2 ^ m) : a <<< k < 2 ^ (m + k) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos k)

theorem bf64FoldNat_lt {a m : ℕ} (ha : a < 2 ^ m) : bf64FoldNat a < 2 ^ (m + 4) := by
  have hle : ∀ j ≤ 4, 2 ^ (m + j) ≤ 2 ^ (m + 4) := fun j hj ↦
    Nat.pow_le_pow_right (by omega) (by omega)
  refine Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ?_ ?_) ?_) ?_
  · exact Nat.lt_of_lt_of_le ha (hle 0 (by omega))
  · exact Nat.lt_of_lt_of_le (shiftLeft_lt_two_pow ha) (hle 1 (by omega))
  · exact Nat.lt_of_lt_of_le (shiftLeft_lt_two_pow ha) (hle 3 (by omega))
  · exact shiftLeft_lt_two_pow ha

/-- The low 64 bits of the fold of a word. -/
theorem bf64FoldNat_mod_two_pow_64 (a : ℕ) (ha : a < 2 ^ 64) :
    bf64FoldNat a % 2 ^ 64 = a ^^^ a <<< 1 % 2 ^ 64 ^^^ a <<< 3 % 2 ^ 64 ^^^ a <<< 4 % 2 ^ 64 := by
  simp only [bf64FoldNat, Nat.xor_mod_two_pow, Nat.mod_eq_of_lt ha]

/-- The bits of the fold of a word above bit 64. -/
theorem bf64FoldNat_shiftRight_64 (a : ℕ) (ha : a < 2 ^ 64) :
    bf64FoldNat a >>> 64 = a >>> 63 ^^^ a >>> 61 ^^^ a >>> 60 := by
  simp only [bf64FoldNat, Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_zero _ _ ha, Nat.zero_xor,
    shiftLeft_shiftRight_of_le _ _ _ (by omega : 1 ≤ 64),
    shiftLeft_shiftRight_of_le _ _ _ (by omega : 3 ≤ 64),
    shiftLeft_shiftRight_of_le _ _ _ (by omega : 4 ≤ 64)]

/-- A product with `X^4 + X^3 + X + 1`, written as `0x1B`, is a fold. -/
theorem carryLessMulNat_0x1B {h : ℕ} (hh : h < 2 ^ 64) :
    carryLessMulNat h 0x1B 64 = bf64FoldNat h := by
  rw [show (0x1B : ℕ) = 1 ^^^ 1 <<< 1 ^^^ 1 <<< 3 ^^^ 1 <<< 4 by decide]
  simp only [carryLessMulNat_xor_right, carryLessMulNat_shiftLeft_right,
    carryLessMulNat_one_right, Nat.mod_eq_of_lt hh, bf64FoldNat]

/-! ### The reduction kernel -/

/-- `foldLo` is the low 64 bits of the fold. -/
theorem toNat_foldLo (w : UInt64) : (foldLo w).toNat = bf64FoldNat w.toNat % 2 ^ 64 := by
  have hs1 : (1 : UInt64).toNat % 64 = 1 := rfl
  have hs3 : (3 : UInt64).toNat % 64 = 3 := rfl
  have hs4 : (4 : UInt64).toNat % 64 = 4 := rfl
  simp only [foldLo, UInt64.toNat_xor, UInt64.toNat_shiftLeft, hs1, hs3, hs4,
    bf64FoldNat_mod_two_pow_64 _ w.toNat_lt]

/-- `foldHi` is the part of the fold above bit 64. -/
theorem toNat_foldHi (w : UInt64) : (foldHi w).toNat = bf64FoldNat w.toNat >>> 64 := by
  have hs60 : (60 : UInt64).toNat % 64 = 60 := rfl
  have hs61 : (61 : UInt64).toNat % 64 = 61 := rfl
  have hs63 : (63 : UInt64).toNat % 64 = 63 := rfl
  simp only [foldHi, UInt64.toNat_xor, UInt64.toNat_shiftRight, hs60, hs61, hs63,
    bf64FoldNat_shiftRight_64 _ w.toNat_lt]

/-- `reduce` computes the reduction of the 128-bit word given by its two words. -/
theorem toNat_reduce (lo hi : UInt64) :
    (reduce lo hi).toNat = bf64ReduceNat (lo.toNat ^^^ hi.toNat <<< 64) := by
  have hlo := lo.toNat_lt
  have hhi := hi.toNat_lt
  have hF : bf64FoldNat hi.toNat < 2 ^ 68 := bf64FoldNat_lt hhi
  have hFs : bf64FoldNat hi.toNat >>> 64 < 2 ^ 4 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hF)
  have hGG : bf64FoldNat (bf64FoldNat hi.toNat >>> 64) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (bf64FoldNat_lt hFs) (Nat.pow_le_pow_right (by omega) (by omega))
  simp only [reduce, UInt64.toNat_xor, toNat_foldLo, toNat_foldHi, bf64ReduceNat,
    Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow, Nat.shiftRight_eq_zero _ _ hlo,
    Nat.shiftLeft_shiftRight, shiftLeft_mod_two_pow_of_le _ _ _ (by omega : 64 ≤ 64),
    Nat.mod_eq_of_lt hlo, Nat.mod_mod, Nat.zero_xor, Nat.xor_zero, Nat.mod_eq_of_lt hGG]
  generalize bf64FoldNat hi.toNat % 2 ^ 64 = A
  generalize bf64FoldNat (bf64FoldNat hi.toNat >>> 64) = B
  ac_rfl

/-! ### Multiplication and squaring -/

/-- `mul` computes the reduction of the carry-less product. -/
theorem toNat_mul (a b : UInt64) :
    (mul a b).toNat = bf64ReduceNat (carryLessMulNat a.toNat b.toNat 64) := by
  rw [mul, toNat_reduce, toNat_bmul64, toNat_bmul64Hi, Nat.mod_two_pow_xor_shiftRight_shiftLeft]

/-- Bit `i` of the high half of a word. -/
private theorem testBit_shiftRight_32 (x : UInt64) (i : ℕ) :
    (x >>> 32).toNat.testBit i = x.toNat.testBit (32 + i) := by
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
    Nat.testBit_shiftRight]

/-- The two spread halves of a word are its carry-less square. -/
theorem spread_halves (a : UInt64) :
    (spread32 a).toNat ^^^ (spread32 (a >>> 32)).toNat <<< 64 =
      carryLessMulNat a.toNat a.toNat 64 := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  rw [testBit_carryLessMulNat_self a.toNat_lt]
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_spread32', testBit_shiftRight_32]
  have ha : ∀ j, 64 ≤ j → a.toNat.testBit j = false := fun j hj ↦
    testBit_lt_two_pow_of_le a.toNat_lt hj
  by_cases h1 : k < 64
  · simp [h1, show ¬ 64 ≤ k by omega]
  by_cases h2 : k < 128
  · simp [h1, show 64 ≤ k by omega, show k - 64 < 64 by omega,
      show (k - 64) % 2 = k % 2 by omega, show 32 + (k - 64) / 2 = k / 2 by omega]
  · simp [show ¬ k < 64 by omega, show ¬ k - 64 < 64 by omega, ha (k / 2) (by omega)]

/-- `square` computes the reduction of the carry-less square. -/
theorem toNat_square (a : UInt64) :
    (square a).toNat = bf64ReduceNat (carryLessMulNat a.toNat a.toNat 64) := by
  rw [square, toNat_reduce, spread_halves]

/-- Squaring agrees with multiplication. -/
theorem square_eq_mul (a : UInt64) : square a = mul a a :=
  UInt64.toNat_inj.mp (by rw [toNat_square, toNat_mul])

end BF64.Fast
