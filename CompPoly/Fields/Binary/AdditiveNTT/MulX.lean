/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Fields.Binary.AdditiveNTT.Coset
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp

/-!
# Multiplication by `X` in the novel polynomial basis

In the novel polynomial basis of [LCH14], each set bit `l` of `w` contributes a factor
`Ŵ_l` to `X_w`. Since `X = β 0 · Ŵ_0`, multiplying by `X` starts at the lowest bit.
At each set bit, `normalized_sq_eq` replaces `Ŵ_l²` by `Ŵ_l + a_l Ŵ_{l+1}`. The first
term keeps the current index. The second clears bit `l` and carries to the next bit.

`novelBasisMulXMatrix` drops the term of index `2 ^ c` in the last column.
`novelBasisMulX_eval` proves that in characteristic 2, under `Independent β c`, the
matrix multiplies the value at `x` by `x` when the last input coefficient is zero.

## References

* [Lin, S.-J., Chung, W.-H., and Han, Y. S., *Novel polynomial basis and its application
    to Reed-Solomon erasure codes*][LCH14]
-/

public section

namespace AdditiveNTT.Coset

open Finset

variable {F : Type*} [Field F]

/-- The coefficient of `Ŵ_{l+1}` in the expansion of `Ŵ_l²`. -/
@[expose] def novelBasisRatio (β : ℕ → F) (l : ℕ) : F :=
  vanishing β (l + 1) (β (l + 1)) / vanishing β l (β l) ^ 2

/-- Squaring a normalized subspace polynomial gives a linear combination of it and the next. -/
theorem normalized_sq_eq [CharP F 2] {β : ℕ → F} {c l : ℕ} (hβ : Independent β c)
    (hl : l + 1 < c) (x : F) :
    normalized β l x ^ 2 =
      normalized β l x + novelBasisRatio β l * normalized β (l + 1) x := by
  have h₀ := vanishing_basis_ne_zero β hβ (show l < c by omega)
  have h₁ := vanishing_basis_ne_zero β hβ hl
  rw [add_comm, ← CharTwo.sub_eq_add, eq_sub_iff_add_eq]
  unfold normalized novelBasisRatio
  field_simp
  rw [vanishing_succ' β l x]

/-- On a Cantor basis, both normalization factors equal one. -/
theorem novelBasisRatio_cantor [CharP F 2] {β : ℕ → F} {l : ℕ} (hβ : IsCantor β (l + 2)) :
    novelBasisRatio β l = 1 := by
  rw [novelBasisRatio, vanishing_basis_cantor hβ (Nat.lt_succ_self (l + 1)),
    vanishing_basis_cantor hβ (show l < l + 2 by omega), one_pow, div_one]

/-- Carry expansion of `Ŵ_l · X_w` as pairs of indices and coefficients.
In characteristic 2, when `Independent β c`, `fuel + l = c`, and `w + 2 ^ l < 2 ^ c`, the
sum of `p.2 * novel β c p.1 x` over the returned list equals `normalized β l x * novel β c w x`.
Each carry consumes one unit of fuel, so `fuel` covers all carries up to bit `l + fuel - 1`. -/
@[expose] def novelBasisMulWTerms (β : ℕ → F) : (fuel l w : ℕ) → List (ℕ × F)
  | 0, l, w => [(w + 2 ^ l, 1)]
  | fuel + 1, l, w =>
    if w.testBit l then
      (w, 1) :: (novelBasisMulWTerms β fuel (l + 1) (w - 2 ^ l)).map
        fun p => (p.1, novelBasisRatio β l * p.2)
    else [(w + 2 ^ l, 1)]

/-- Carry expansion of `X · X_w` scaled by `X = β 0 · Ŵ_0`, with fuel `c`.
In characteristic 2, when `Independent β c` and `w + 1 < 2 ^ c`, every term has index
below `2 ^ c` and the list evaluates to `x * novel β c w x`. For the boundary index
`w = 2 ^ c - 1`, the overflow term at index `2 ^ c` is only guaranteed to represent the
untruncated product when `Independent β (c + 1)` holds; `novelBasisMulXMatrix` drops that
overflow entry. -/
@[expose] def novelBasisMulXColumn (β : ℕ → F) (c w : ℕ) : List (ℕ × F) :=
  (novelBasisMulWTerms β c 0 w).map fun p => (p.1, β 0 * p.2)

/-- Column `w` gives the coefficients of `X · X_w` with indices below `2 ^ c`, dropping the
overflow term of index `2 ^ c` in column `2 ^ c - 1`. -/
@[expose] def novelBasisMulXMatrix (c : ℕ) (β : ℕ → F) : Matrix (Fin (2 ^ c)) (Fin (2 ^ c)) F :=
  fun i w => (((novelBasisMulXColumn β c w.val).filter fun p => p.1 == i.val).map Prod.snd).sum

/-- Multiplication by `X` on novel-basis coefficients, truncated to `2 ^ c` terms. -/
@[expose] def novelBasisMulXLin (c : ℕ) (β : ℕ → F) :
    (Fin (2 ^ c) → F) →ₗ[F] (Fin (2 ^ c) → F) :=
  Matrix.mulVecLin (novelBasisMulXMatrix c β)

/-- Setting a clear bit leaves all other bits unchanged. -/
private theorem testBit_set_clear {w l j : ℕ} (hw : w.testBit l = false) (hj : j ≠ l) :
    (w + 2 ^ l).testBit j = w.testBit j := by
  rcases lt_or_gt_of_ne hj with h | h
  · rw [add_comm, Nat.testBit_two_pow_add_gt h]
  · simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at hw
    rw [show j = (j - l - 1 + 1) + l by omega, Nat.testBit_add, Nat.testBit_add w,
      Nat.add_div_right _ (Nat.two_pow_pos l), Nat.testBit_add_one, Nat.testBit_add_one]
    rw [show (w / 2 ^ l + 1) / 2 = w / 2 ^ l / 2 by omega]

/-- Setting bit `l` inserts the factor `Ŵ_l` into the novel basis product. -/
private theorem novel_set_clear (β : ℕ → F) {c w l : ℕ} (hl : l < c)
    (hw : w.testBit l = false) (x : F) :
    novel β c (w + 2 ^ l) x = normalized β l x * novel β c w x := by
  have h := mem_range.mpr hl
  unfold novel
  rw [← mul_prod_erase _ _ h, ← mul_prod_erase (range c)
    (fun j => if w.testBit j then normalized β j x else 1) h]
  simp only [Nat.add_comm w, Nat.testBit_two_pow_add_eq, hw, Bool.not_false, ↓reduceIte,
    Bool.false_eq_true, one_mul]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [Nat.add_comm _ w, testBit_set_clear hw (mem_erase.mp hj).1]

/-- Each term of the product has index at most `w + 2 ^ l`. -/
private theorem terms_bound (β : ℕ → F) (fuel l w : ℕ) (p : ℕ × F)
    (hp : p ∈ novelBasisMulWTerms β fuel l w) : p.1 ≤ w + 2 ^ l := by
  induction fuel generalizing l w p with
  | zero =>
    simp only [novelBasisMulWTerms, List.mem_singleton] at hp
    exact hp ▸ le_rfl
  | succ fuel ih =>
    rw [novelBasisMulWTerms] at hp
    split at hp
    next hw =>
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.le_add_right _ _
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      have h := ih _ _ _ hq
      rw [pow_succ] at h
      have := Nat.ge_two_pow_of_testBit hw
      exact h.trans (by omega)
    next =>
      simp only [List.mem_singleton] at hp
      exact hp ▸ le_rfl

/-- Scaling the coefficients scales the value of a list of terms. -/
private theorem sum_scaled {R : Type*} [NonUnitalSemiring R] (ps : List (ℕ × R)) (a : R)
    (f : ℕ → R) :
    ((ps.map fun p => (p.1, a * p.2)).map fun p => p.2 * f p.1).sum =
      a * (ps.map fun p => p.2 * f p.1).sum := by
  simp only [List.map_map, Function.comp_def, mul_assoc]
  exact List.sum_map_mul_left ps (fun p => p.2 * f p.1) a

/-- When the product fits, the terms evaluate to `Ŵ_l · X_w`. -/
private theorem terms_eval [CharP F 2] {β : ℕ → F} {c : ℕ} (hβ : Independent β c)
    (fuel l w : ℕ) (hf : fuel + l = c) (hw : w + 2 ^ l < 2 ^ c) (x : F) :
    ((novelBasisMulWTerms β fuel l w).map fun p => p.2 * novel β c p.1 x).sum =
      normalized β l x * novel β c w x := by
  have hl : l < c := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (Nat.lt_of_add_left_lt hw)
  induction fuel generalizing l w with
  | zero => omega
  | succ fuel ih =>
    rw [novelBasisMulWTerms]
    split
    next hbit =>
      have hw' : w - 2 ^ l + 2 ^ (l + 1) < 2 ^ c := by
        have := Nat.ge_two_pow_of_testBit hbit
        rw [pow_succ]
        omega
      have hl' : l + 1 < c :=
        (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (Nat.lt_of_add_left_lt hw')
      have he : 2 ^ l + (w - 2 ^ l) = w :=
        Nat.add_sub_of_le (Nat.ge_two_pow_of_testBit hbit)
      have hb : (w - 2 ^ l).testBit l = false := by
        have ht := Nat.testBit_two_pow_add_eq (w - 2 ^ l) l
        rw [he, hbit] at ht
        simpa using ht.symm
      have hn := novel_set_clear β hl hb x
      rw [Nat.add_comm, he] at hn
      rw [List.map_cons, List.sum_cons, one_mul, sum_scaled _ _ (fun j => novel β c j x)]
      rw [ih (l + 1) (w - 2 ^ l) (by omega) hw' hl', hn,
        ← mul_assoc (normalized β l x), ← sq, normalized_sq_eq hβ hl' x, add_mul, mul_assoc]
    next hbit =>
      simp [novel_set_clear β hl (Bool.eq_false_iff.mpr hbit) x]

/-- The column for `X · X_w` has no terms above index `w + 1`. -/
private theorem column_bound (β : ℕ → F) (c w : ℕ) (p : ℕ × F)
    (hp : p ∈ novelBasisMulXColumn β c w) : p.1 ≤ w + 1 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  simpa using terms_bound β c 0 w q hq

/-- Grouping terms by index preserves their value when every index fits in the vector. -/
private theorem sum_grouped {R : Type*} [NonUnitalCommSemiring R] (n : ℕ) (f : ℕ → R)
    (ps : List (ℕ × R))
    (hp : ∀ p ∈ ps, p.1 < n) :
    (∑ i : Fin n, f i * ((ps.filter fun p => p.1 == i.val).map Prod.snd).sum) =
      (ps.map fun p => p.2 * f p.1).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hi := hp p List.mem_cons_self
    let k : Fin n := ⟨p.1, hi⟩
    rw [List.map_cons, List.sum_cons, ← ih (fun q hq => hp q (List.mem_cons_of_mem _ hq))]
    have hs : p.2 * f p.1 = ∑ i : Fin n, if k = i then p.2 * f i else 0 := by
      simp [k]
    rw [hs, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : k = i
    · subst i
      simp [k, mul_add, mul_comm]
    · have hne : p.1 ≠ i.val := fun e => h (Fin.ext e)
      simp [h, hne]

/-- A column with space for the leading term evaluates to `x · X_w(x)`. -/
private theorem column_eval [CharP F 2] {β : ℕ → F} {c : ℕ} (hβ : Independent β c)
    (w : Fin (2 ^ c)) (hw : w.val + 1 < 2 ^ c) (x : F) :
    (∑ i : Fin (2 ^ c), novel β c i x * novelBasisMulXMatrix c β i w) =
      x * novel β c w x := by
  unfold novelBasisMulXMatrix
  rw [sum_grouped _ (fun i => novel β c i x) _ (fun p hp =>
    (column_bound β c w p hp).trans_lt hw)]
  rw [novelBasisMulXColumn, sum_scaled _ _ (fun j => novel β c j x)]
  rw [terms_eval hβ c 0 w (by omega) (by simpa using hw) x, ← mul_assoc]
  have hc : 0 < c := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hw
  have hn : β 0 ≠ 0 := by simpa using vanishing_basis_ne_zero β hβ hc
  rw [normalized, vanishing_zero, vanishing_zero, mul_div_cancel₀ _ hn]

/-- In characteristic two, if the first `c` basis elements are independent and the last
coefficient is zero, the shifted coefficients evaluate to `x` times the original value. -/
theorem novelBasisMulX_eval [CharP F 2] {β : ℕ → F} {c : ℕ} (hβ : Independent β c)
    (m : Fin (2 ^ c) → F) (hm : m ⟨2 ^ c - 1, Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos⟩ = 0)
    (x : F) :
    ∑ i : Fin (2 ^ c), (novelBasisMulXMatrix c β).mulVec m i * novel β c i.val x =
      x * ∑ w : Fin (2 ^ c), m w * novel β c w.val x := by
  change dotProduct ((novelBasisMulXMatrix c β).mulVec m) (fun i => novel β c i.val x) = _
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w.val + 1 < 2 ^ c
  · rw [Matrix.vecMul, dotProduct, column_eval hβ w hw, mul_assoc, mul_comm _ (m w)]
  · have hlast : w.val = 2 ^ c - 1 := by omega
    have hz : m w = 0 := (congrArg m (Fin.ext hlast)).trans hm
    rw [hz, mul_zero, zero_mul, mul_zero]

end AdditiveNTT.Coset
