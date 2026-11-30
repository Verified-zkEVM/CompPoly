/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

import all CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Kernel

/-!
# Correctness of the fast GHASH squaring

This module proves that `FastBF128Ghash.square` computes the reduced carry-less square:

* `testBit_spread32`: `spread32` moves bit `i` of the low half of a word to bit `2 i`.
* `FastBF128Ghash.toNat_square`: `FastBF128Ghash.square a` is the GHASH reduction of the
  carry-less square of `a`, so `FastBF128Ghash.square_eq_mul` holds.

A bit map records, for each bit of a word, which bit of the input it holds, if any. Each
stage `(y ||| y <<< k) &&& m` of `spread32` acts on bit maps by `spreadMap`, provided that
the two bits it combines are never both selected (`SpreadOk`). `decide` checks these
conditions and the final bit map for all 64 positions. The square of the word then follows
from `BinaryField.testBit_carryLessMulNat_self`. The bit maps and the lemmas about single
stages are private to this module.

Like `CompPoly.Fields.Binary.BF128Ghash.Fast.Kernel`, the module imports no polynomial ring.
-/

public section

namespace BF128Ghash.Fast

open BinaryField

/-! ### Bit maps -/

/-- The bit that a bit map entry selects from `x`: `some i` is bit `i`, and `none` is zero. -/
private def selBit (x : ℕ) : Option ℕ → Bool
  | none => false
  | some i => x.testBit i

/-- The bit map of `(y ||| y <<< k) &&& m`, where `S` is the bit map of `y`. -/
private def spreadMap (S : ℕ → Option ℕ) (k m n : ℕ) : Option ℕ :=
  if m.testBit n then (if k ≤ n then (S n).or (S (n - k)) else S n) else none

/-- The two bits that `(y ||| y <<< k) &&& m` combines are never both selected. -/
private def SpreadOk (S : ℕ → Option ℕ) (k m : ℕ) : Prop :=
  ∀ n < 64, m.testBit n = true → k ≤ n → S n = none ∨ S (n - k) = none

/-- `SpreadOk` is decidable, so `decide` checks the stages of `spread32`. -/
@[instance_reducible] private def decidableSpreadOk (S : ℕ → Option ℕ) (k m : ℕ) :
    Decidable (SpreadOk S k m) := by
  unfold SpreadOk
  infer_instance

attribute [local instance] decidableSpreadOk

/-- Bit `n` of one stage `(y ||| y <<< k) &&& m`. -/
private theorem testBit_or_shiftLeft_and (y k m : UInt64) (hk : k.toNat < 64) {n : ℕ}
    (hn : n < 64) :
    ((y ||| y <<< k) &&& m).toNat.testBit n =
      (m.toNat.testBit n && (y.toNat.testBit n ||
        (decide (k.toNat ≤ n) && y.toNat.testBit (n - k.toNat)))) := by
  simp only [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk,
    Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    decide_eq_true hn, Bool.true_and]
  cases m.toNat.testBit n <;> simp [Bool.and_comm]

/-- A stage of `spread32` acts on bit maps by `spreadMap`. -/
private theorem selBit_spreadMap {x : ℕ} {y k m : UInt64} {S : ℕ → Option ℕ} (hk : k.toNat < 64)
    (hy : ∀ n < 64, y.toNat.testBit n = selBit x (S n)) (hok : SpreadOk S k.toNat m.toNat)
    {n : ℕ} (hn : n < 64) :
    ((y ||| y <<< k) &&& m).toNat.testBit n = selBit x (spreadMap S k.toNat m.toNat n) := by
  rw [testBit_or_shiftLeft_and y k m hk hn, spreadMap]
  cases hm : m.toNat.testBit n
  · rfl
  · by_cases hkn : k.toNat ≤ n
    · rw [hy n hn, hy (n - k.toNat) (by omega)]
      rcases hok n hn hm hkn with h | h <;> simp [hkn, h, selBit]
    · simp [hkn, hy n hn]

/-- Bit `n` of a masked word. -/
private theorem testBit_and_eq (y m : UInt64) (n : ℕ) :
    (y &&& m).toNat.testBit n = (m.toNat.testBit n && y.toNat.testBit n) := by
  rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_comm]

/-! ### `spread32` -/

/-- The bit map of `x &&& 0xFFFFFFFF`. -/
private def spreadMap0 (n : ℕ) : Option ℕ :=
  if (0x00000000FFFFFFFF : UInt64).toNat.testBit n then some n else none

/-- The bit maps of the stages of `spread32`. -/
private def spreadMap1 : ℕ → Option ℕ :=
  spreadMap spreadMap0 (16 : UInt64).toNat (0x0000FFFF0000FFFF : UInt64).toNat
@[inherit_doc spreadMap1] private def spreadMap2 : ℕ → Option ℕ :=
  spreadMap spreadMap1 (8 : UInt64).toNat (0x00FF00FF00FF00FF : UInt64).toNat
@[inherit_doc spreadMap1] private def spreadMap3 : ℕ → Option ℕ :=
  spreadMap spreadMap2 (4 : UInt64).toNat (0x0F0F0F0F0F0F0F0F : UInt64).toNat
@[inherit_doc spreadMap1] private def spreadMap4 : ℕ → Option ℕ :=
  spreadMap spreadMap3 (2 : UInt64).toNat (0x3333333333333333 : UInt64).toNat
@[inherit_doc spreadMap1] private def spreadMap5 : ℕ → Option ℕ :=
  spreadMap spreadMap4 (1 : UInt64).toNat (0x5555555555555555 : UInt64).toNat

private theorem spreadMaps_ok :
    SpreadOk spreadMap0 (16 : UInt64).toNat (0x0000FFFF0000FFFF : UInt64).toNat ∧
    SpreadOk spreadMap1 (8 : UInt64).toNat (0x00FF00FF00FF00FF : UInt64).toNat ∧
    SpreadOk spreadMap2 (4 : UInt64).toNat (0x0F0F0F0F0F0F0F0F : UInt64).toNat ∧
    SpreadOk spreadMap3 (2 : UInt64).toNat (0x3333333333333333 : UInt64).toNat ∧
    SpreadOk spreadMap4 (1 : UInt64).toNat (0x5555555555555555 : UInt64).toNat ∧
    ∀ n < 64, spreadMap5 n = if n % 2 = 0 then some (n / 2) else none := by
  decide

/-- `spread32` moves bit `i` of the low half to bit `2 i` and clears the odd bits. -/
theorem testBit_spread32 (x : UInt64) {n : ℕ} (hn : n < 64) :
    (spread32 x).toNat.testBit n = (decide (n % 2 = 0) && x.toNat.testBit (n / 2)) := by
  obtain ⟨o1, o2, o3, o4, o5, hT⟩ := spreadMaps_ok
  have h0 : ∀ n < 64, (x &&& 0x00000000FFFFFFFF).toNat.testBit n =
      selBit x.toNat (spreadMap0 n) := fun n _ ↦ by
    rw [testBit_and_eq, spreadMap0]
    cases (0x00000000FFFFFFFF : UInt64).toNat.testBit n <;> rfl
  have h1 := fun n (hn : n < 64) ↦ selBit_spreadMap (by decide) h0 o1 hn
  have h2 := fun n (hn : n < 64) ↦ selBit_spreadMap (by decide) h1 o2 hn
  have h3 := fun n (hn : n < 64) ↦ selBit_spreadMap (by decide) h2 o3 hn
  have h4 := fun n (hn : n < 64) ↦ selBit_spreadMap (by decide) h3 o4 hn
  have h5 := fun n (hn : n < 64) ↦ selBit_spreadMap (by decide) h4 o5 hn
  refine (h5 n hn).trans ?_
  change selBit x.toNat (spreadMap5 n) = _
  rw [hT n hn]
  by_cases h : n % 2 = 0 <;> simp [h, selBit]

/-- `spread32` on all bit positions. -/
private theorem testBit_spread32' (x : UInt64) (n : ℕ) :
    (spread32 x).toNat.testBit n =
      (decide (n < 64) && decide (n % 2 = 0) && x.toNat.testBit (n / 2)) := by
  by_cases hn : n < 64
  · simp [testBit_spread32 x hn, hn]
  · simp [hn, testBit_lt_two_pow_of_le (spread32 x).toNat_lt (Nat.le_of_not_lt hn)]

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
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_spread32', testBit_shiftRight_32]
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
