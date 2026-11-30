/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

import all CompPoly.Fields.Binary.Common.WordDefs
import all CompPoly.Fields.Binary.Common.CarryLessNat
public import CompPoly.Fields.Binary.Common.WordDefs
public import CompPoly.Fields.Binary.Common.CarryLessNat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Correctness of the 64-bit carry-less word kernels

This module proves that the word kernels of `CompPoly.Fields.Binary.Common.WordDefs` compute
carry-less products, stated with `BinaryField.carryLessMulNat`:

* `toNat_bmul64`: `bmul64 x y` is the low 64 bits of the carry-less product of `x` and `y`.
* `testBit_rev64`: `rev64` reverses the 64 bits of a word.
* `toNat_bmul64Hi`: `bmul64Hi (rev64 x) (rev64 y)` is the high 64 bits of the product.
* `testBit_spread32`: `spread32` moves bit `i` of the low half of a word to bit `2 i`.
* `lowWord_eq`: `lowWord n` is `n.toUInt64` on every platform.

The proof of `toNat_bmul64` reads the integer product of two operands masked to every
fourth bit as a sum of carry-less coefficient counts times powers of two
(`mul_mod_two_pow_eq_sum_clCount`). A count is at most 15 below bit 60, and only every
fourth count is nonzero, so the counts below a kept bit never carry into it
(`testBit_sum_of_sparse`).

For `spread32`, a bit map records, for each bit of a word, which bit of the input it holds,
if any. Each stage `(y ||| y <<< k) &&& m` acts on bit maps by `spreadMap`, provided that the
two bits it combines are never both selected (`SpreadOk`). `decide` checks these conditions
and the final bit map for all 64 positions. The bit maps and the lemmas about single stages
are private to this module.

The module imports no polynomial ring, so executable field arithmetic can import it.
-/

public section

namespace BinaryField

/-! ### Binary expansions -/

private theorem ite_testBit_eq_div_mod (m W : ℕ) :
    (if m.testBit W then 1 else 0) = m / 2 ^ W % 2 := by
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ W) with h | h <;>
    simp [Nat.testBit_eq_decide_div_mod_eq, h]

/-- The binary expansion of the low `W` bits of a natural number. -/
private theorem sum_testBit_mul_two_pow (m W : ℕ) :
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
private theorem sum_lt_of_sparse (f : ℕ → ℕ) (r : ℕ) (hres : ∀ l, f l ≠ 0 → l % 4 = r % 4) :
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
private theorem testBit_sum_of_sparse (f : ℕ → ℕ) {k L : ℕ} (hkL : k < L)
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

private theorem xor_lt_64 {a b : ℕ} (ha : a < 64) (hb : b < 64) : a ^^^ b < 64 :=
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
theorem testBit_spread32' (x : UInt64) (n : ℕ) :
    (spread32 x).toNat.testBit n =
      (decide (n < 64) && decide (n % 2 = 0) && x.toNat.testBit (n / 2)) := by
  by_cases hn : n < 64
  · simp [testBit_spread32 x hn, hn]
  · simp [hn, testBit_lt_two_pow_of_le (spread32 x).toNat_lt (Nat.le_of_not_lt hn)]

end BinaryField
