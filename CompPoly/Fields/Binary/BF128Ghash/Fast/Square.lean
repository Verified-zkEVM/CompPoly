/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

import all CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Kernel
public import CompPoly.Fields.Binary.Common.Word

/-!
# Correctness of the fast GHASH squaring

This module proves that `FastBF128Ghash.square` computes the reduced carry-less square:
`FastBF128Ghash.toNat_square` states that `FastBF128Ghash.square a` is the GHASH reduction of
the carry-less square of `a`, so `FastBF128Ghash.square_eq_mul` holds.

The proof reads the four spread half-limbs bit by bit with `BinaryField.testBit_spread32'` of
`CompPoly.Fields.Binary.Common.Word` and compares them with
`BinaryField.testBit_carryLessMulNat_self`.

Like `CompPoly.Fields.Binary.BF128Ghash.Fast.Kernel`, the module imports no polynomial ring.
-/

public section

namespace BF128Ghash.Fast

open BinaryField

/-- Bit `i` of the high half of a word. -/
private theorem testBit_shiftRight_32 (x : UInt64) (i : ℕ) :
    (x >>> 32).toNat.testBit i = x.toNat.testBit (32 + i) := by
  rw [UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 by decide,
    Nat.testBit_shiftRight]

/-- The four spread half-limbs of a word are its carry-less square. -/
private theorem spread_limbs (lo hi : UInt64) :
    (spread32 lo).toNat ^^^ (spread32 (lo >>> 32)).toNat <<< 64 ^^^ (spread32 hi).toNat <<< 128 ^^^
        (spread32 (hi >>> 32)).toNat <<< 192 =
      carryLessMulNat (lo.toNat ^^^ hi.toNat <<< 64) (lo.toNat ^^^ hi.toNat <<< 64) 128 := by
  have hlt : lo.toNat ^^^ hi.toNat <<< 64 < 2 ^ 128 := by
    rw [← FastBF128Ghash.toNat_mk]
    exact FastBF128Ghash.toNat_lt _
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  rw [testBit_carryLessMulNat_self hlt]
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, BinaryField.testBit_spread32',
    testBit_shiftRight_32]
  have hlo : ∀ j, 64 ≤ j → lo.toNat.testBit j = false := fun j hj ↦
    testBit_lt_two_pow_of_le lo.toNat_lt hj
  have hhi : ∀ j, 64 ≤ j → hi.toNat.testBit j = false := fun j hj ↦
    testBit_lt_two_pow_of_le hi.toNat_lt hj
  by_cases h1 : k < 64
  · simp [h1, show ¬ 64 ≤ k by omega, show ¬ 128 ≤ k by omega, show ¬ 192 ≤ k by omega,
      show ¬ 64 ≤ k / 2 by omega]
  by_cases h2 : k < 128
  · simp [h1, show 64 ≤ k by omega, show ¬ 128 ≤ k by omega, show ¬ 192 ≤ k by omega,
      show ¬ 64 ≤ k / 2 by omega, show k - 64 < 64 by omega, show (k - 64) % 2 = k % 2 by omega,
      show 32 + (k - 64) / 2 = k / 2 by omega]
  by_cases h3 : k < 192
  · simp [h1, show 64 ≤ k by omega, show 128 ≤ k by omega, show ¬ 192 ≤ k by omega,
      show 64 ≤ k / 2 by omega, show ¬ k - 64 < 64 by omega, show k - 128 < 64 by omega,
      show (k - 128) % 2 = k % 2 by omega, show (k - 128) / 2 = k / 2 - 64 by omega,
      hlo (k / 2) (by omega)]
  by_cases h4 : k < 256
  · simp [h1, show 64 ≤ k by omega, show 128 ≤ k by omega, show 192 ≤ k by omega,
      show 64 ≤ k / 2 by omega, show ¬ k - 64 < 64 by omega, show ¬ k - 128 < 64 by omega,
      show k - 192 < 64 by omega, show (k - 192) % 2 = k % 2 by omega,
      show 32 + (k - 192) / 2 = k / 2 - 64 by omega, hlo (k / 2) (by omega)]
  · simp [show ¬ k < 64 by omega, show ¬ k - 64 < 64 by omega, show ¬ k - 128 < 64 by omega,
      show ¬ k - 192 < 64 by omega, hlo (k / 2) (by omega), hhi (k / 2 - 64) (by omega)]

/-- `FastBF128Ghash.square` computes the GHASH reduction of the carry-less square. -/
theorem FastBF128Ghash.toNat_square (a : FastBF128Ghash) :
    (FastBF128Ghash.square a).toNat = ghashReduceNat (carryLessMulNat a.toNat a.toNat 128) := by
  simp only [FastBF128Ghash.square, toNat_reduce, spread_limbs, ← toNat_eq_xor]

/-- Squaring agrees with multiplication. -/
theorem FastBF128Ghash.square_eq_mul (a : FastBF128Ghash) :
    FastBF128Ghash.square a = FastBF128Ghash.mul a a :=
  FastBF128Ghash.toNat_injective (by rw [toNat_square, toNat_mul])

end BF128Ghash.Fast
