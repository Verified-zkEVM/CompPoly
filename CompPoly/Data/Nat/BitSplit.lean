/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

/-!
# Splitting a natural number at a bit

`Nat.mod_two_pow_xor_shiftRight_shiftLeft` splits a natural number at bit `k` into its low `k`
bits and its bits from `k` upward. The module imports only Lean core, so the carry-less
kernels can use the lemma without importing `CompPoly.Data.Nat.Bitwise`.
-/

public section

namespace Nat

/-- Splitting a natural number at bit `k`: its low `k` bits, exclusive-or its bits from `k`
upward. This is `num_eq_highBits_xor_lowBits` with `%` and shifts in place of `getLowBits` and
`getHighBits`. -/
theorem mod_two_pow_xor_shiftRight_shiftLeft (n k : Nat) :
    n % 2 ^ k ^^^ (n >>> k) <<< k = n := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h : i < k
  · simp [h, Nat.not_le.mpr h]
  · have : k + (i - k) = i := by omega
    simp [h, Nat.le_of_not_lt h, this]

end Nat
