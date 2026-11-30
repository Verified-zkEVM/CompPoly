/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Fields.Binary.Common.Arithmetic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Carry-less multiplication of natural numbers

A natural number denotes a binary polynomial: bit `i` is the coefficient of `X^i`.
`carryLessMulNat a b n` multiplies the polynomial of `a`, truncated below `X^n`, by the
polynomial of `b`. It is the exclusive-or of `b <<< i` over the set bits `i < n` of `a`.

This module states the algebra of that product without polynomials: distributivity over
exclusive-or on both sides, compatibility with left shifts on both sides, and the
coefficient formula `testBit_carryLessMulNat`, which reads bit `k` as the parity of the
number of pairs `i + j = k` with bit `i` of `a` and bit `j` of `b` set. The pairs of a square
cancel except `i = j`, so the square spreads the bits of `a` to the even positions
(`testBit_carryLessMulNat_self`). The module also identifies the bit-vector product
`carryLessMul` with `carryLessMulNat`.

Fast carry-less kernels state their correctness against this product. The module imports
neither polynomial rings nor quotients, so the executable arithmetic modules can import
their kernel proofs.
-/

public section

namespace BinaryField

/-! ### Exclusive-or normal forms -/

theorem nat_xor_left_comm (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem nat_xor_cancel_left (a b : ℕ) : a ^^^ (a ^^^ b) = b := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem nat_xor_xor_xor_cancel (a b c : ℕ) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
  rw [Nat.xor_assoc, nat_xor_left_comm c, Nat.xor_self, Nat.xor_zero]

/-- Splitting a natural number at bit `k` into a low part and a shifted high part. -/
theorem mod_two_pow_xor_shiftRight_shiftLeft (n k : ℕ) : n % 2 ^ k ^^^ (n >>> k) <<< k = n := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases h : i < k
  · simp [h, Nat.not_le.mpr h]
  · have : k + (i - k) = i := by omega
    simp [h, Nat.le_of_not_lt h, this]

/-- Shifting left then right by at least as much is a single right shift. -/
theorem shiftLeft_shiftRight_of_le (n k m : ℕ) (h : k ≤ m) :
    n <<< k >>> m = n >>> (m - k) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have h1 : m + i - k = m - k + i := by omega
  simp [show k ≤ m + i by omega, h1]

/-- Truncating a left shift at a width above the shift. -/
theorem shiftLeft_mod_two_pow (n k m : ℕ) (h : k ≤ m) :
    n <<< k % 2 ^ m = (n % 2 ^ (m - k)) <<< k := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hi : k ≤ i
  · simp only [hi, decide_true, Bool.true_and]
    by_cases him : i < m
    · simp [him, show i - k < m - k by omega]
    · simp [him, show ¬ i - k < m - k by omega]
  · simp [hi]

/-- Shifting left then right by at most as much is a single left shift. -/
theorem shiftLeft_shiftRight_of_ge (n k m : ℕ) (h : m ≤ k) :
    n <<< k >>> m = n <<< (k - m) := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have h1 : m + i - k = i - (k - m) := by omega
  by_cases hi : k - m ≤ i
  · simp [hi, show k ≤ m + i by omega, h1]
  · simp [hi, show ¬ k ≤ m + i by omega]

/-- A left shift by at least the width truncates to zero. -/
theorem shiftLeft_mod_two_pow_of_le (n k m : ℕ) (h : m ≤ k) : n <<< k % 2 ^ m = 0 := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hi : i < m
  · simp [show ¬ k ≤ i by omega]
  · simp [hi]

/-- Disjoint limbs combine by exclusive-or. -/
theorem add_mul_two_pow_eq_xor {lo : ℕ} (hi : ℕ) {w : ℕ} (hlo : lo < 2 ^ w) :
    lo + hi * 2 ^ w = lo ^^^ hi <<< w := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlo, Nat.testBit_xor,
    Nat.testBit_shiftLeft]
  by_cases h : i < w
  · simp [h, Nat.not_le.mpr h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by omega)
      (Nat.le_of_not_lt h)))]
    simp [h, Nat.le_of_not_lt h]

/-- Truncating a natural number below its width does nothing. -/
theorem shiftRight_eq_zero_of_lt {n k : ℕ} (h : n < 2 ^ k) : n >>> k = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt h

/-! ### The product -/

/-- The carry-less product of the polynomial of `a`, truncated below `X^n`, with the
polynomial of `b`: the exclusive-or of `b <<< i` over the set bits `i < n` of `a`. -/
def carryLessMulNat (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => carryLessMulNat a b n ^^^ (if a.testBit n then b <<< n else 0)

@[simp] theorem carryLessMulNat_zero (a b : ℕ) : carryLessMulNat a b 0 = 0 := by rfl

theorem carryLessMulNat_succ (a b n : ℕ) :
    carryLessMulNat a b (n + 1) =
      carryLessMulNat a b n ^^^ (if a.testBit n then b <<< n else 0) := by rfl

/-- The product distributes over exclusive-or in its first factor. -/
theorem carryLessMulNat_xor_left (a a' b n : ℕ) :
    carryLessMulNat (a ^^^ a') b n = carryLessMulNat a b n ^^^ carryLessMulNat a' b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [carryLessMulNat_succ, ih, Nat.testBit_xor]
    cases a.testBit n <;> cases a'.testBit n <;> simp only [Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.xor_zero] <;>
      first | ac_rfl | exact (nat_xor_xor_xor_cancel _ _ _).symm

/-- The product distributes over exclusive-or in its second factor. -/
theorem carryLessMulNat_xor_right (a b b' n : ℕ) :
    carryLessMulNat a (b ^^^ b') n = carryLessMulNat a b n ^^^ carryLessMulNat a b' n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [carryLessMulNat_succ, ih, Nat.shiftLeft_xor_distrib]
    cases a.testBit n
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.xor_zero]
    · simp only [↓reduceIte]
      ac_rfl

/-- Shifting the second factor shifts the product. -/
theorem carryLessMulNat_shiftLeft_right (a b k n : ℕ) :
    carryLessMulNat a (b <<< k) n = carryLessMulNat a b n <<< k := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [carryLessMulNat_succ, ih, Nat.shiftLeft_xor_distrib]
    cases a.testBit n
    · simp
    · simp only [↓reduceIte, ← Nat.shiftLeft_add, Nat.add_comm k n]

/-- A first factor with no set bits below `n` contributes nothing. -/
theorem carryLessMulNat_eq_zero (a b n : ℕ) (h : ∀ i < n, a.testBit i = false) :
    carryLessMulNat a b n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [carryLessMulNat_succ, ih fun i hi ↦ h i (by omega), h n (by omega)]
    simp

/-- Bits of the first factor at or above its width contribute nothing. -/
theorem carryLessMulNat_of_lt (a b : ℕ) {m n : ℕ} (ha : a < 2 ^ m) (hmn : m ≤ n) :
    carryLessMulNat a b n = carryLessMulNat a b m := by
  induction n with
  | zero => rw [Nat.le_zero.mp hmn]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with h | h
    · rw [h]
    · rw [carryLessMulNat_succ, ih (by omega),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega)
          (by omega)))]
      simp

/-- Shifting the first factor shifts the product. -/
theorem carryLessMulNat_shiftLeft_left (a b k n : ℕ) :
    carryLessMulNat (a <<< k) b (n + k) = carryLessMulNat a b n <<< k := by
  induction n with
  | zero =>
    rw [Nat.zero_add, carryLessMulNat_eq_zero _ _ _ fun i hi ↦ by
      simp [Nat.testBit_shiftLeft, Nat.not_le.mpr hi]]
    simp
  | succ n ih =>
    rw [Nat.add_right_comm, carryLessMulNat_succ, ih, carryLessMulNat_succ,
      Nat.shiftLeft_xor_distrib]
    have hbit : (a <<< k).testBit (n + k) = a.testBit n := by
      simp [Nat.testBit_shiftLeft]
    rw [hbit]
    cases a.testBit n
    · simp
    · simp only [↓reduceIte, ← Nat.shiftLeft_add]

/-- Multiplying by one truncates the first factor. -/
theorem carryLessMulNat_one_right (a n : ℕ) : carryLessMulNat a 1 n = a % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [carryLessMulNat_succ, ih]
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow]
    by_cases hin : i = n
    · subst hin
      cases h : a.testBit i <;> simp [Nat.one_shiftLeft]
    · have : (if a.testBit n = true then 1 <<< n else 0).testBit i = false := by
        split <;> simp [Nat.one_shiftLeft, Ne.symm hin]
      rw [this, Bool.xor_false]
      by_cases hi : i < n
      · simp [hi, show i < n + 1 by omega]
      · simp [hi, show ¬ i < n + 1 by omega]

/-- The product of operands below `2 ^ n` and `2 ^ m` is below `2 ^ (n + m)`. -/
theorem carryLessMulNat_lt {b m : ℕ} (a n : ℕ) (hb : b < 2 ^ m) :
    carryLessMulNat a b n < 2 ^ (n + m) := by
  induction n with
  | zero => simpa using Nat.two_pow_pos m
  | succ n ih =>
    rw [carryLessMulNat_succ]
    have hle : 2 ^ (n + m) ≤ 2 ^ (n + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    refine Nat.xor_lt_two_pow (Nat.lt_of_lt_of_le ih hle) ?_
    split
    · rw [Nat.shiftLeft_eq]
      calc b * 2 ^ n < 2 ^ m * 2 ^ n := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos n)
        _ = 2 ^ (n + m) := by rw [← Nat.pow_add, Nat.add_comm]
        _ ≤ 2 ^ (n + 1 + m) := hle
    · exact Nat.two_pow_pos _

/-! ### Coefficients -/

/-- The number of pairs `i + j = k` with `i < n`, bit `i` of `a` set and bit `j` of `b`
set. Its parity is coefficient `k` of the carry-less product. -/
def clCount (a b n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, if a.testBit i = true ∧ i ≤ k ∧ b.testBit (k - i) = true then 1 else 0

theorem clCount_succ (a b n k : ℕ) : clCount a b (n + 1) k = clCount a b n k +
    if a.testBit n = true ∧ n ≤ k ∧ b.testBit (k - n) = true then 1 else 0 :=
  Finset.sum_range_succ _ _

/-- Adding at most one to a count flips its parity exactly when one is added. -/
theorem decide_add_mod_two (s t : ℕ) (ht : t ≤ 1) :
    decide ((s + t) % 2 = 1) = (decide (s % 2 = 1) ^^ decide (t = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;>
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [Nat.add_mod, h]

/-- Bit `k` of the carry-less product is the parity of `clCount`. -/
theorem testBit_carryLessMulNat (a b n k : ℕ) :
    (carryLessMulNat a b n).testBit k = decide (clCount a b n k % 2 = 1) := by
  induction n with
  | zero => simp [clCount]
  | succ n ih =>
    rw [carryLessMulNat_succ, Nat.testBit_xor, ih, clCount_succ,
      decide_add_mod_two _ _ (by split <;> omega)]
    congr 1
    by_cases ha : a.testBit n = true
    · by_cases hk : n ≤ k
      · simp [ha, hk, Nat.testBit_shiftLeft]
      · simp [ha, hk, Nat.testBit_shiftLeft]
    · simp [ha]

/-! ### Squares -/

/-- A sum over `range n` of a function that vanishes from `N` on is its sum over `range N`. -/
theorem sum_range_eq_of_vanish {f : ℕ → ℕ} {n N : ℕ} (hf : ∀ i, N ≤ i → f i = 0) (h : N ≤ n) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range N, f i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun i _ ↦ hf (N + i) (by omega)), Nat.add_zero]

/-- A sum over `0, …, k` of a function symmetric under `i ↦ k - i` has the parity of its
middle term. -/
theorem sum_range_symm_mod_two {g : ℕ → ℕ} {k : ℕ} (hg : ∀ i ≤ k, g (k - i) = g i) :
    (∑ i ∈ Finset.range (k + 1), g i) % 2 = (if k % 2 = 0 then g (k / 2) else 0) % 2 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hrefl : ∑ j ∈ Finset.range m, g (m + (1 + j)) = ∑ j ∈ Finset.range m, g j := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj := Finset.mem_range.1 hj
      rw [show m + (1 + (m - 1 - j)) = 2 * m - j by omega]
      exact hg j (by omega)
    rw [show 2 * m + 1 = m + (1 + m) by omega, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_one, hrefl]
    simp only [Nat.add_zero, Nat.mul_mod_right, ↓reduceIte, show 2 * m / 2 = m by omega]
    omega
  · have hrefl : ∑ j ∈ Finset.range (m + 1), g (m + 1 + j) =
        ∑ j ∈ Finset.range (m + 1), g j := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj := Finset.mem_range.1 hj
      rw [show m + 1 + (m + 1 - 1 - j) = 2 * m + 1 - j by omega]
      exact hg j (by omega)
    rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, Finset.sum_range_add, hrefl]
    simp only [show (2 * m + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte, Nat.zero_mod]
    omega

/-- The carry-less square of a word spreads its bits: bit `2 i` is bit `i`, and odd bits are
zero. -/
theorem testBit_carryLessMulNat_self {a n : ℕ} (ha : a < 2 ^ n) (k : ℕ) :
    (carryLessMulNat a a n).testBit k = (decide (k % 2 = 0) && a.testBit (k / 2)) := by
  let f : ℕ → ℕ := fun i ↦ if a.testBit i = true ∧ i ≤ k ∧ a.testBit (k - i) = true then 1 else 0
  have hvan : ∀ i, k + 1 ≤ i → f i = 0 := fun i hi ↦ by simp only [f]; split_ifs <;> omega
  have hvan' : ∀ i, n ≤ i → f i = 0 := fun i hi ↦ by
    simp only [f, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right
      (by omega) hi)), Bool.false_eq_true, false_and, ↓reduceIte]
  have hcount : clCount a a n k = ∑ i ∈ Finset.range (k + 1), f i := by
    change ∑ i ∈ Finset.range n, f i = _
    rw [← sum_range_eq_of_vanish (n := n + (k + 1)) hvan' (by omega),
      sum_range_eq_of_vanish hvan (by omega)]
  have hsym : ∀ i ≤ k, f (k - i) = f i := by
    intro i hi
    simp only [f, Nat.sub_sub_self hi]
    by_cases h1 : a.testBit i <;> by_cases h2 : a.testBit (k - i) <;> simp [h1, h2, hi]
  rw [testBit_carryLessMulNat, hcount, sum_range_symm_mod_two hsym]
  by_cases hk : k % 2 = 0
  · have hkk : k - k / 2 = k / 2 := by omega
    by_cases hb : a.testBit (k / 2) <;> simp [f, hk, hb, hkk, Nat.div_le_self]
  · simp [hk]

/-! ### Bit vectors -/

private theorem foldl_val {α : Type} (g : α → ℕ → α) (x : α) (n : ℕ) :
    Fin.foldl (n + 1) (fun acc (i : Fin (n + 1)) ↦ g acc i.val) x =
      g (Fin.foldl n (fun acc (i : Fin n) ↦ g acc i.val) x) n := by
  rw [Fin.foldl_succ_last]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- The bit-vector carry-less product is `carryLessMulNat`, truncated to the result
width. -/
theorem toNat_carryLessMul {v w : ℕ} (a b : BitVec v) (h : v ≤ w) :
    (carryLessMul (w := w) a b).toNat = carryLessMulNat a.toNat b.toNat v % 2 ^ w := by
  let g : BitVec w → ℕ → BitVec w := fun acc i ↦
    if a.getLsbD i then acc ^^^ (zeroExtendTo b <<< i) else acc
  have key : ∀ n, (Fin.foldl n (fun acc (i : Fin n) ↦ g acc i.val) 0).toNat =
      carryLessMulNat a.toNat b.toNat n % 2 ^ w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [foldl_val, carryLessMulNat_succ, Nat.xor_mod_two_pow]
      simp only [g, BitVec.getLsbD] at ih ⊢
      split
      · rw [BitVec.toNat_xor, ih, BitVec.toNat_shiftLeft, toNat_zeroExtendTo b h]
      · simpa using ih
  exact key v

/-- The 128-bit carry-less product is `carryLessMulNat` over the 128 bits of `a`. -/
theorem toNat_clMul (a b : B128) :
    (clMul a b).toNat = carryLessMulNat a.toNat b.toNat 128 := by
  rw [clMul, toNat_carryLessMul a b (by omega),
    Nat.mod_eq_of_lt (carryLessMulNat_lt _ 128 b.isLt)]

end BinaryField
