/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

import all CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
import all CompPoly.Fields.Binary.Common.CarryLessNat
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
public import CompPoly.Fields.Binary.Common.CarryLessNat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Correctness of the 64-bit carry-less kernels

This module proves that the word kernels of `CompPoly.Fields.Binary.BF128Ghash.Fast.Defs`
compute carry-less products, stated with `BinaryField.carryLessMulNat`:

* `toNat_bmul64`: `bmul64 x y` is the low 64 bits of the carry-less product of `x` and `y`.
* `testBit_rev64`: `rev64` reverses the 64 bits of a word.
* `toNat_bmul64Hi`: `bmul64Hi (rev64 x) (rev64 y)` is the high 64 bits of the product.
* `lowWord_eq`: `lowWord n` is `n.toUInt64` on every platform.

The proof of `toNat_bmul64` reads the integer product of two operands masked to every
fourth bit as a sum of carry-less coefficient counts times powers of two
(`mul_mod_two_pow_eq_sum_clCount`). A count is at most 15 below bit 60, and only every
fourth count is nonzero, so the counts below a kept bit never carry into it
(`testBit_sum_of_sparse`).

The module imports no polynomial ring, so the executable GHASH arithmetic can import it.
-/

public section

namespace BF128Ghash.Fast

open BinaryField

/-! ### Binary expansions -/

theorem ite_testBit_eq_div_mod (m W : ℕ) : (if m.testBit W then 1 else 0) = m / 2 ^ W % 2 := by
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ W) with h | h <;>
    simp [Nat.testBit_eq_decide_div_mod_eq, h]

/-- The binary expansion of the low `W` bits of a natural number. -/
theorem sum_testBit_mul_two_pow (m W : ℕ) :
    ∑ l ∈ Finset.range W, (if m.testBit l then 1 else 0) * 2 ^ l = m % 2 ^ W := by
  induction W with
  | zero => simp [Nat.mod_one]
  | succ W ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, ite_testBit_eq_div_mod, Nat.mul_comm]

/-- The integer product of the low `n` bits of `a` with `b` is the sum of the carry-less
coefficient counts times powers of two. -/
theorem mul_mod_two_pow_eq_sum_clCount {a b m L : ℕ} (hb : b < 2 ^ m) :
    ∀ n, n + m ≤ L →
      a % 2 ^ n * b = ∑ l ∈ Finset.range L, clCount a b n l * 2 ^ l := by
  intro n
  induction n with
  | zero => intro _; simp [clCount, Nat.mod_one]
  | succ n ih =>
    intro hn
    rw [Nat.mod_pow_succ, Nat.add_mul, ih (by omega)]
    simp only [clCount_succ, Nat.add_mul, Finset.sum_add_distrib, Nat.add_left_cancel_iff]
    have hbn : b <<< n < 2 ^ L := by
      rw [Nat.shiftLeft_eq]
      calc b * 2 ^ n < 2 ^ m * 2 ^ n := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos n)
        _ = 2 ^ (n + m) := by rw [← Nat.pow_add, Nat.add_comm]
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← ite_testBit_eq_div_mod]
    by_cases ha : a.testBit n = true
    · have hsum := sum_testBit_mul_two_pow (b <<< n) L
      rw [Nat.mod_eq_of_lt hbn, Nat.shiftLeft_eq] at hsum
      simp only [ha, ↓reduceIte, true_and, Nat.mul_assoc, Nat.one_mul]
      rw [Nat.mul_comm (2 ^ n) b, ← hsum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show b * 2 ^ n = b <<< n from (Nat.shiftLeft_eq b n).symm, Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    · simp [ha]

/-! ### Reading a bit of a sparse sum -/

/-- A sum of terms `f l * 2 ^ l` below `2 ^ m` whose coefficients are at most 15 and vanish
off one residue class modulo 4. -/
theorem sum_lt_of_sparse (f : ℕ → ℕ) (r : ℕ) (hres : ∀ l, f l ≠ 0 → l % 4 = r % 4) :
    ∀ m, m % 4 = r % 4 → (∀ l < m, f l ≤ 15) → ∑ l ∈ Finset.range m, f l * 2 ^ l < 2 ^ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hle
    by_cases h4 : m < 4
    · rw [Finset.sum_eq_zero fun l hl ↦ ?_]
      · exact Nat.two_pow_pos m
      · have hl := Finset.mem_range.mp hl
        have : f l = 0 := by
          by_contra hne
          have := hres l hne
          omega
        simp [this]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 4 := ⟨m - 4, by omega⟩
      have hz : ∀ d, 0 < d → d < 4 → f (m' + d) = 0 := fun d hd hd4 ↦ by
        by_contra hne
        have := hres _ hne
        omega
      have ih' := ih m' (by omega) (by omega) fun l hl ↦ hle l (by omega)
      simp only [Finset.sum_range_succ, show m' + 4 = m' + 3 + 1 from rfl,
        show m' + 3 = m' + 2 + 1 from rfl, show m' + 2 = m' + 1 + 1 from rfl]
      rw [hz 1 (by omega) (by omega), hz 2 (by omega) (by omega), hz 3 (by omega) (by omega)]
      have hf : f m' * 2 ^ m' ≤ 15 * 2 ^ m' := Nat.mul_le_mul_right _ (hle m' (by omega))
      have hp : 2 ^ (m' + 1 + 1 + 1 + 1) = 2 ^ m' * 16 := by rw [Nat.pow_add 2 m' 4]
      rw [hp]
      omega

/-- Bit `k` of a sum of terms `f l * 2 ^ l` is the parity of `f k`, when the coefficients
below `k` are at most 15 and vanish off the residue class of `k` modulo 4. -/
theorem testBit_sum_of_sparse (f : ℕ → ℕ) {k L : ℕ} (hkL : k < L)
    (hres : ∀ l, f l ≠ 0 → l % 4 = k % 4) (hle : ∀ l < k, f l ≤ 15) :
    (∑ l ∈ Finset.range L, f l * 2 ^ l).testBit k = decide (f k % 2 = 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, L = k + (d + 1) := ⟨L - k - 1, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_range_succ']
  have hlow := sum_lt_of_sparse f k hres k rfl hle
  have hhigh : ∑ t ∈ Finset.range d, f (k + (t + 1)) * 2 ^ (k + (t + 1)) + f (k + 0) * 2 ^ (k + 0)
      = 2 ^ k * (2 * ∑ t ∈ Finset.range d, f (k + (t + 1)) * 2 ^ t + f k) := by
    rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum, Nat.add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Nat.pow_add, Nat.pow_succ]
      ring
    · ring
  rw [hhigh, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlow]
  simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.testBit_zero]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]

/-! ### Operands with holes -/

/-- The mask of the bits of a 64-bit word at positions congruent to `i` modulo 4. -/
def holeMask (i : ℕ) : ℕ := 0x1111111111111111 <<< i

theorem holeMask_lt (i : ℕ) (hi : i < 4) : holeMask i < 2 ^ 64 := by
  interval_cases i <;> decide

private theorem testBit_holeMask_aux :
    ∀ i < 4, ∀ p < 64, (holeMask i).testBit p = decide (p % 4 = i) := by
  decide

theorem testBit_holeMask (i p : ℕ) (hi : i < 4) :
    (holeMask i).testBit p = decide (p < 64 ∧ p % 4 = i) := by
  by_cases hp : p < 64
  · simp [testBit_holeMask_aux i hi p hp, hp]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (holeMask_lt i hi)
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [hp]

theorem testBit_and_holeMask (X i p : ℕ) (hi : i < 4) (h : (X &&& holeMask i).testBit p) :
    p % 4 = i := by
  simp only [Nat.testBit_and, testBit_holeMask i p hi, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h.2.2

theorem and_holeMask_lt (X i : ℕ) (hi : i < 4) : X &&& holeMask i < 2 ^ 64 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (holeMask_lt i hi)

/-- A 64-bit word is the exclusive-or of its four masked residue classes. -/
theorem xor_and_holeMask {X : ℕ} (hX : X < 2 ^ 64) :
    (X &&& holeMask 0) ^^^ (X &&& holeMask 1) ^^^ (X &&& holeMask 2) ^^^ (X &&& holeMask 3) =
      X := by
  refine Nat.eq_of_testBit_eq fun p ↦ ?_
  simp only [Nat.testBit_xor, Nat.testBit_and, testBit_holeMask _ p (by omega : 0 < 4),
    testBit_holeMask _ p (by omega : 1 < 4), testBit_holeMask _ p (by omega : 2 < 4),
    testBit_holeMask _ p (by omega : 3 < 4)]
  by_cases hp : p < 64
  · have : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [hp, h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hX
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [hp]

/-- The carry-less coefficient count of operands confined to residue classes `i` and `j`
vanishes off the class `i + j`. -/
theorem clCount_eq_zero_of_mod {a b i j n l : ℕ} (ha : ∀ p, a.testBit p = true → p % 4 = i)
    (hb : ∀ q, b.testBit q = true → q % 4 = j) (hl : l % 4 ≠ (i + j) % 4) :
    clCount a b n l = 0 := by
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs with h
  · obtain ⟨hap, hpl, hbq⟩ := h
    have h1 := ha p hap
    have h2 := hb _ hbq
    omega
  · rfl

private theorem sum_residue_le :
    ∀ i < 4, ∑ p ∈ Finset.range 64, (if p % 4 = i ∧ p ≤ 59 then 1 else 0) ≤ 15 := by
  decide

/-- Below bit 60, a coefficient count with one operand confined to a residue class is at
most 15. -/
theorem clCount_le_fifteen {a b i l : ℕ} (hi : i < 4)
    (ha : ∀ p, a.testBit p = true → p % 4 = i) (hl : l ≤ 59) : clCount a b 64 l ≤ 15 := by
  refine Nat.le_trans (Finset.sum_le_sum fun p _ ↦ ?_) (sum_residue_le i hi)
  split
  · rename_i h
    simp [ha p h.1, show p ≤ 59 by omega]
  · exact Nat.zero_le _

/-- On a bit in the residue class `i + j`, the integer product of operands confined to the
residue classes `i` and `j` agrees with their carry-less product. -/
theorem testBit_mul_eq_testBit_carryLessMulNat {a b i j k : ℕ} (hi : i < 4)
    (ha : ∀ p, a.testBit p = true → p % 4 = i) (hb : ∀ q, b.testBit q = true → q % 4 = j)
    (ha' : a < 2 ^ 64) (hb' : b < 2 ^ 64) (hk : k < 64) (hkr : k % 4 = (i + j) % 4) :
    (a * b).testBit k = (carryLessMulNat a b 64).testBit k := by
  have hprod := mul_mod_two_pow_eq_sum_clCount (a := a) (L := 128) hb' 64 (by omega)
  rw [Nat.mod_eq_of_lt ha'] at hprod
  rw [hprod, testBit_carryLessMulNat, testBit_sum_of_sparse _ (by omega)]
  · intro l hne
    by_contra h
    exact hne (clCount_eq_zero_of_mod ha hb (by omega))
  · intro l hl
    by_cases h : l % 4 = k % 4
    · exact clCount_le_fifteen hi ha (by omega)
    · rw [clCount_eq_zero_of_mod ha hb (by omega)]
      omega

/-- The carry-less product of masked operands has no bits off the residue class of the
sum of the masks. -/
theorem testBit_carryLessMulNat_holeMask_eq_false (X Y n k i j : ℕ) (hi : i < 4) (hj : j < 4)
    (h : (i + j) % 4 ≠ k % 4) :
    (carryLessMulNat (X &&& holeMask i) (Y &&& holeMask j) n).testBit k = false := by
  rw [testBit_carryLessMulNat, clCount_eq_zero_of_mod (testBit_and_holeMask X i · hi)
    (testBit_and_holeMask Y j · hj) (Ne.symm h)]
  rfl

theorem testBit_mul_holeMask (X Y k i j : ℕ) (hi : i < 4) (hj : j < 4) (hk : k < 64)
    (h : (i + j) % 4 = k % 4) :
    ((X &&& holeMask i) * (Y &&& holeMask j)).testBit k =
      (carryLessMulNat (X &&& holeMask i) (Y &&& holeMask j) 64).testBit k :=
   testBit_mul_eq_testBit_carryLessMulNat hi (testBit_and_holeMask X i · hi)
    (testBit_and_holeMask Y j · hj) (and_holeMask_lt X i hi) (and_holeMask_lt Y j hj) hk h.symm

/-! ### `bmul64` -/

private theorem bool_xor_eq_bne (a b : Bool) : (a ^^ b) = (a != b) := by rfl

private local instance : Std.Commutative (α := Bool) (· != ·) := ⟨fun _ _ ↦ bne_comm⟩

theorem toNat_hole0 : (0x1111111111111111 : UInt64).toNat = holeMask 0 := by decide
theorem toNat_hole1 : (0x2222222222222222 : UInt64).toNat = holeMask 1 := by decide
theorem toNat_hole2 : (0x4444444444444444 : UInt64).toNat = holeMask 2 := by decide
theorem toNat_hole3 : (0x8888888888888888 : UInt64).toNat = holeMask 3 := by decide

/-- `bmul64 x y` is the low 64 bits of the carry-less product of `x` and `y`. -/
theorem toNat_bmul64 (x y : UInt64) :
    (bmul64 x y).toNat = carryLessMulNat x.toNat y.toNat 64 % 2 ^ 64 := by
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < 64
  · have hX := x.toNat_lt
    have hY := y.toNat_lt
    conv_rhs => rw [← xor_and_holeMask hX, ← xor_and_holeMask hY]
    simp only [bmul64, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_xor, UInt64.toNat_mul,
      toNat_hole0, toNat_hole1, toNat_hole2, toNat_hole3, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_xor, Nat.testBit_mod_two_pow, carryLessMulNat_xor_left,
      carryLessMulNat_xor_right]
    simp (disch := omega) only [testBit_holeMask]
    have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases this with h | h | h | h <;>
    · simp (disch := omega) only [h, hk, testBit_carryLessMulNat_holeMask_eq_false,
        testBit_mul_holeMask, decide_true, Bool.true_and, and_self, Bool.and_true]
      simp only [Bool.xor_false, Bool.false_xor, Bool.and_false, Bool.or_false, Bool.false_or,
        and_false, decide_false, Nat.zero_ne_one, Nat.succ_ne_self, OfNat.zero_ne_ofNat,
        OfNat.one_ne_ofNat, bool_xor_eq_bne]
      ac_rfl
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bmul64 x y).toNat_lt
      (Nat.pow_le_pow_right (by omega) (by omega))), Nat.testBit_mod_two_pow]
    simp [hk]

/-! ### `rev64` -/

/-- The conditions under which `swapBits · k m` moves bit `n ^^^ k` of a word to bit `n`,
for every `n < 64`: a bit of `m` marks the lower bit of a swapped pair. -/
@[expose] def SwapMask (k m : ℕ) : Prop :=
  ∀ n < 64, (m.testBit n = true → n + k < 64 ∧ n ^^^ k = n + k ∧
      ¬ (k ≤ n ∧ m.testBit (n - k) = true)) ∧
    (m.testBit n = false → k ≤ n ∧ m.testBit (n - k) = true ∧ n ^^^ k = n - k)

instance (k m : ℕ) : Decidable (SwapMask k m) := by
  unfold SwapMask
  infer_instance

theorem testBit_lt_two_pow_of_le {X W n : ℕ} (hX : X < 2 ^ W) (hn : W ≤ n) :
    X.testBit n = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by omega) hn))

/-- One stage of a bit-reversal network: bit `n` of `swapBits x k m` is bit `n ^^^ k` of `x`. -/
theorem testBit_swapBits (x k m : UInt64) (hk : k.toNat < 64) (hm : SwapMask k.toNat m.toNat)
    {n : ℕ} (hn : n < 64) :
    (swapBits x k m).toNat.testBit n = x.toNat.testBit (n ^^^ k.toNat) := by
  obtain ⟨h1, h2⟩ := hm n hn
  simp only [swapBits, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_shiftRight,
    UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true hn,
    Bool.true_and]
  cases hmn : m.toNat.testBit n
  · obtain ⟨hkn, hmk, hx⟩ := h2 hmn
    simp [hkn, hmk, hx]
  · obtain ⟨_, hx, hno⟩ := h1 hmn
    by_cases hkn : k.toNat ≤ n
    · have hmk : m.toNat.testBit (n - k.toNat) = false := by
        simpa [hkn] using hno
      simp [hkn, hmk, hx, Nat.add_comm]
    · simp [hkn, hx, Nat.add_comm]

private theorem xor_32_facts :
    ∀ n < 64, (n < 32 → n ^^^ 32 = n + 32) ∧ (32 ≤ n → n ^^^ 32 = n - 32) := by
  decide

/-- The last stage of `rev64` exchanges the two 32-bit halves. -/
theorem testBit_swapHalves (x : UInt64) {n : ℕ} (hn : n < 64) :
    ((x >>> 32) ||| (x <<< 32)).toNat.testBit n = x.toNat.testBit (n ^^^ 32) := by
  obtain ⟨h1, h2⟩ := xor_32_facts n hn
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  simp only [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, h32,
    Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    decide_eq_true hn, Bool.true_and]
  by_cases h : n < 32
  · simp [h1 h, Nat.add_comm, Nat.not_le.mpr h]
  · rw [testBit_lt_two_pow_of_le x.toNat_lt (by omega : 64 ≤ 32 + n)]
    simp [Nat.le_of_not_lt h, h2 (Nat.le_of_not_lt h)]

theorem xor_lt_64 {a b : ℕ} (ha : a < 64) (hb : b < 64) : a ^^^ b < 64 :=
  Nat.xor_lt_two_pow (n := 6) ha hb

private theorem xor_63_eq : ∀ n < 64, n ^^^ 32 ^^^ 16 ^^^ 8 ^^^ 4 ^^^ 2 ^^^ 1 = 63 - n := by
  decide

/-- `rev64` reverses the bits of a word. -/
theorem testBit_rev64 (x : UInt64) {n : ℕ} (hn : n < 64) :
    (rev64 x).toNat.testBit n = x.toNat.testBit (63 - n) := by
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have e2 : (2 : UInt64).toNat = 2 := rfl
  have e4 : (4 : UInt64).toNat = 4 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  have l1 := xor_lt_64 hn (by decide : 32 < 64)
  have l2 := xor_lt_64 l1 (by decide : 16 < 64)
  have l3 := xor_lt_64 l2 (by decide : 8 < 64)
  have l4 := xor_lt_64 l3 (by decide : 4 < 64)
  have l5 := xor_lt_64 l4 (by decide : 2 < 64)
  simp only [rev64]
  rw [testBit_swapHalves _ hn, testBit_swapBits _ _ _ (by decide) (by decide) l1, e16,
    testBit_swapBits _ _ _ (by decide) (by decide) l2, e8,
    testBit_swapBits _ _ _ (by decide) (by decide) l3, e4,
    testBit_swapBits _ _ _ (by decide) (by decide) l4, e2,
    testBit_swapBits _ _ _ (by decide) (by decide) l5, e1, xor_63_eq n hn]

/-- `rev64` is linear over exclusive-or. -/
theorem rev64_xor (x y : UInt64) : rev64 (x ^^^ y) = rev64 x ^^^ rev64 y := by
  refine UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun n ↦ ?_)
  rw [UInt64.toNat_xor, Nat.testBit_xor]
  by_cases hn : n < 64
  · rw [testBit_rev64 _ hn, testBit_rev64 _ hn, testBit_rev64 _ hn, UInt64.toNat_xor,
      Nat.testBit_xor]
  · simp [testBit_lt_two_pow_of_le (rev64 _).toNat_lt (Nat.le_of_not_lt hn)]

/-! ### `bmul64Hi` -/

/-- The coefficient counts of the reversed words are the reflected counts. -/
theorem clCount_rev64 (x y : UInt64) {k : ℕ} (hk : k < 64) :
    clCount (rev64 x).toNat (rev64 y).toNat 64 k = clCount x.toNat y.toNat 64 (126 - k) := by
  unfold clCount
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.mp hj
  rw [testBit_rev64 _ hj, testBit_rev64 _ (by omega : k - j < 64)]
  by_cases hjk : j ≤ k
  · rw [show 63 - (k - j) = 126 - k - (64 - 1 - j) by omega, show 63 - j = 64 - 1 - j by omega]
    simp [hjk, show 64 - 1 - j ≤ 126 - k by omega]
  · rw [testBit_lt_two_pow_of_le y.toNat_lt (by omega : 64 ≤ 126 - k - (64 - 1 - j))]
    simp [hjk]

/-- A product of 64-bit operands has no bit at or above 127. -/
theorem testBit_carryLessMulNat_of_le {a b k : ℕ} (hb : b < 2 ^ 64) (hk : 127 ≤ k) :
    (carryLessMulNat a b 64).testBit k = false := by
  rw [testBit_carryLessMulNat, clCount, Finset.sum_eq_zero fun i hi ↦ ?_]
  · rfl
  · have hi := Finset.mem_range.mp hi
    rw [testBit_lt_two_pow_of_le hb (by omega : 64 ≤ k - i)]
    simp

/-- `bmul64Hi (rev64 x) (rev64 y)` is the high 64 bits of the carry-less product of `x` and
`y`. -/
theorem toNat_bmul64Hi (x y : UInt64) :
    (bmul64Hi (rev64 x) (rev64 y)).toNat = carryLessMulNat x.toNat y.toNat 64 >>> 64 := by
  refine Nat.eq_of_testBit_eq fun n ↦ ?_
  have h1 : (1 : UInt64).toNat % 64 = 1 := rfl
  simp only [bmul64Hi, UInt64.toNat_shiftRight, h1, Nat.testBit_shiftRight]
  by_cases hn : n < 63
  · rw [testBit_rev64 _ (by omega : 1 + n < 64), toNat_bmul64, Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : 63 - (1 + n) < 64), Bool.true_and, testBit_carryLessMulNat,
      testBit_carryLessMulNat, clCount_rev64 x y (by omega),
      show 126 - (63 - (1 + n)) = 64 + n by omega]
  · rw [testBit_lt_two_pow_of_le (rev64 _).toNat_lt (by omega : 64 ≤ 1 + n),
      testBit_carryLessMulNat_of_le y.toNat_lt (by omega)]

/-! ### Reading the low word of a natural number -/

/-- `lowWord` agrees with `Nat.toUInt64`, whatever the platform's word size. -/
theorem lowWord_eq (n : ℕ) : lowWord n = n.toUInt64 := by
  unfold lowWord
  split
  · next h =>
    apply UInt64.toNat_inj.1
    simp only [Nat.toUSize, USize.toNat_toUInt64, USize.toNat_ofNat', h.1, Nat.reducePow,
      Nat.toUInt64, UInt64.toNat_ofNat']
  · rfl

end BF128Ghash.Fast
