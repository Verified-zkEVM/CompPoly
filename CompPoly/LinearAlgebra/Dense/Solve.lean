/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs

/-!
# Gaussian elimination for square systems

`solveLinearMulti` solves several systems with the same coefficient matrix in one
Gauss-Jordan reduction. `solveLinear` handles a single right-hand side.

The loop stores the matrix by columns. After each pivot, the processed columns agree
with the identity matrix. If the next column has no pivot, it is a linear combination
of the processed columns, contradicting injectivity. Each pivot applies the same
invertible row operation to the coefficient matrix and all right-hand sides.

Each step materializes both blocks as vectors of vectors. This lets the evaluator read
each entry directly without recomputing earlier row operations.
-/

public section

namespace CompPoly

namespace DenseMatrix

variable {F : Type*} {N M : ℕ}

namespace Elimination

/-- Read a materialized block by column and row index. -/
private def readBlock (C : Vector (Vector F N) M) (j : Fin M) (i : Fin N) : F :=
  (C.get j).get i

@[simp] private theorem get_ofFn {α : Type*} (f : Fin N → α) (i : Fin N) :
    (Vector.ofFn f).get i = f i := by
  exact Vector.getElem_ofFn (f := f) i.isLt

/-- First remaining row with a nonzero entry in the current column. -/
private def pivot [Zero F] [DecidableEq F] (todo : List (Fin N)) (a : Fin N → F) : Option (Fin N) :=
  todo.find? fun i ↦ !decide (a i = 0)

/-- Swap the pivot row into slot `k`, normalize it and clear the column. -/
private def reduce [Mul F] [Sub F] (k p : Fin N) (a : Fin N → F) (b : F) (v : Fin N → F) :
    Vector F N :=
  let t := b * v p
  Vector.ofFn fun i ↦ if i = k then t else
    v (Equiv.swap k p i) - a (Equiv.swap k p i) * t

/-- Apply the same pivot operation to each column of a block. -/
private def step [Mul F] [Sub F] (k p : Fin N) (a : Fin N → F) (b : F)
    (C : Fin M → Fin N → F) : Vector (Vector F N) M :=
  Vector.ofFn fun j ↦ reduce k p a b (C j)

/-- Reduce the columns indexed by the remaining list, carrying the right-hand sides along. -/
private def loop [Zero F] [Mul F] [Sub F] [Inv F] [DecidableEq F] :
    List (Fin N) → (Fin N → Fin N → F) → (Fin M → Fin N → F) →
    Option (Fin M → Fin N → F)
  | [], _, B => some B
  | k :: ks, C, B =>
    match pivot (k :: ks) (C k) with
    | none => none
    | some p =>
      let b := (C k p)⁻¹
      let D := step k p (C k) b C
      let Y := step k p (C k) b B
      loop ks (readBlock D) (readBlock Y)

private def combine [AddCommMonoid F] [Mul F] (C : Fin N → Fin N → F)
    (x : Fin N → F) (i : Fin N) : F :=
  ∑ j, C j i * x j

private def unitCol [One F] [Zero F] (k i : Fin N) : F := if i = k then 1 else 0

private theorem pivot_exists [NonAssocSemiring F] [Nontrivial F] [DecidableEq F]
    {C : Fin N → Fin N → F} {k : Fin N} {ks : List (Fin N)}
    (hinj : Function.Injective (combine C))
    (h : ∀ j, j ∉ k :: ks → C j = unitCol j) :
    ∃ p ∈ k :: ks, C k p ≠ 0 ∧ pivot (k :: ks) (C k) = some p := by
  cases hp : pivot (k :: ks) (C k) with
  | some p =>
    exact ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp, rfl⟩
  | none =>
    have hz : ∀ i ∈ k :: ks, C k i = 0 := by
      simpa using List.find?_eq_none.mp hp
    -- Without a pivot, the processed columns span column `k` with coefficients `x`.
    let x : Fin N → F := fun j ↦ if j ∈ k :: ks then 0 else C k j
    have he : combine C x = combine C (unitCol k) := by
      funext i
      have hx (j : Fin N) : C j i * x j = unitCol j i * x j := by
        by_cases hj : j ∈ k :: ks
        · simp only [x, ite_eq_left hj, mul_zero]
        · rw [h j hj]
      unfold combine
      simp_rw [hx]
      simp [unitCol, ite_mul, mul_ite]
      by_cases hi : i ∈ k :: ks
      · simp [x, hz i hi]
      · simp only [x, ite_eq_right hi]
    have := congrFun (hinj he) k
    simp [x, unitCol] at this

private theorem reduce_injective [AddGroup F] [Mul F] [IsLeftCancelMulZero F]
    (k p : Fin N) (a : Fin N → F) {b : F} (hb : b ≠ 0) :
    Function.Injective (fun v ↦ (reduce k p a b v).get) := by
  intro x y h
  have ht := congrFun h k
  simp only [reduce, get_ofFn, ite_true] at ht
  funext i
  by_cases hi : i = p
  · exact hi.symm ▸ mul_left_cancel₀ hb ht
  · have hj : Equiv.swap k p i ≠ k := by
      simpa using (Equiv.swap k p).injective.ne hi
    simpa [reduce, hj, ht] using congrFun h (Equiv.swap k p i)

private theorem combine_step [NonUnitalRing F] (k p : Fin N) (a : Fin N → F) (b : F)
    (C : Fin N → Fin N → F) (x : Fin N → F) :
    combine (readBlock (step k p a b C)) x = (reduce k p a b (combine C x)).get := by
  funext i
  by_cases hi : i = k <;>
    simp [combine, readBlock, step, reduce, hi, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]

private theorem step_unit [DivisionRing F]
    {k p : Fin N} {ks : List (Fin N)} {C : Fin N → Fin N → F}
    (hp : p ∈ k :: ks) (hn : C k p ≠ 0)
    (h : ∀ j, j ∉ k :: ks → C j = unitCol j) :
    ∀ j, j ∉ ks → readBlock (step k p (C k) (C k p)⁻¹ C) j = unitCol j := by
  intro j hj
  funext i
  by_cases hkj : j = k
  · subst j
    by_cases hi : i = k <;> simp [readBlock, step, reduce, unitCol, hi, inv_mul_cancel₀ hn]
  · have hpj : p ≠ j := by rintro rfl; simp [hkj, hj] at hp
    have hswap : Equiv.swap k p i = j ↔ i = j := by
      rw [← Equiv.eq_symm_apply]
      simp [Equiv.swap_apply_of_ne_of_ne hkj hpj.symm]
    rw [readBlock, step, get_ofFn, h j (by simp [hkj, hj])]
    by_cases hi : i = k
    · subst i
      simp [reduce, unitCol, hpj, Ne.symm hkj]
    · simp [reduce, unitCol, hi, hpj, hswap]

private theorem loop_spec [DivisionRing F] [DecidableEq F]
    (todo : List (Fin N)) (C : Fin N → Fin N → F)
    (B X : Fin M → Fin N → F)
    (hinj : Function.Injective (combine C)) (h : ∀ j, j ∉ todo → C j = unitCol j)
    (hs : ∀ r, combine C (X r) = B r) : loop todo C B = some X := by
  induction todo generalizing C B with
  | nil =>
    have hC : C = unitCol := funext fun j ↦ h j (by simp)
    have he : X = B := by
      funext r i
      simpa [combine, hC, unitCol, ite_mul] using congrFun (hs r) i
    rw [loop, he]
  | cons k ks ih =>
    obtain ⟨p, hp, hn, he⟩ := pivot_exists hinj h
    rw [loop, he]
    apply ih
    · intro x y heq
      rw [combine_step, combine_step] at heq
      exact hinj (reduce_injective _ _ _ (inv_ne_zero hn) heq)
    · exact step_unit hp hn h
    · intro r
      funext i
      rw [combine_step, hs, readBlock, step, get_ofFn]

private theorem injective_of_success [DivisionRing F] [DecidableEq F]
    (todo : List (Fin N)) (C : Fin N → Fin N → F)
    (B X : Fin M → Fin N → F) (h : ∀ j, j ∉ todo → C j = unitCol j)
    (hs : loop todo C B = some X) : Function.Injective (combine C) := by
  induction todo generalizing C B with
  | nil =>
    have hC : C = unitCol := funext fun j ↦ h j (by simp)
    intro x y he
    funext i
    simpa [combine, hC, unitCol, ite_mul] using congrFun he i
  | cons k ks ih =>
    cases he : pivot (k :: ks) (C k) with
    | none => simp [loop, he] at hs
    | some p =>
      have hp := List.mem_of_find?_eq_some he
      have hn : C k p ≠ 0 := by simpa using List.find?_some he
      rw [loop, he] at hs
      intro x y hxy
      apply ih _ _ (step_unit hp hn h) hs
      rw [combine_step, combine_step, hxy]

end Elimination

open Elimination

/-- Solve `∑ w, A i w * X j w = B j i` for all `j` in one Gauss-Jordan reduction.
The first index of `B` and `X` selects the right-hand side. Return `none` if `A` is singular. -/
def solveLinearMulti [Zero F] [Mul F] [Sub F] [Inv F] [DecidableEq F]
    (A : Fin N → Fin N → F) (B : Fin M → Fin N → F) :
    Option (Fin M → Fin N → F) :=
  loop (List.finRange N) (fun j i ↦ A i j) B

/-- For an injective coefficient matrix, the solver returns the given simultaneous solution. -/
theorem solveLinearMulti_spec [DivisionRing F] [DecidableEq F]
    (A : Fin N → Fin N → F) (B X : Fin M → Fin N → F)
    (hinj : Function.Injective (fun x : Fin N → F ↦ fun i ↦ ∑ j, A i j * x j))
    (hs : ∀ r i, ∑ j, A i j * X r j = B r i) :
    solveLinearMulti A B = some X :=
  loop_spec _ (fun j i ↦ A i j) B X hinj (by simp) (fun r ↦ funext (hs r))

/-- A singular matrix yields no result, even when all right-hand sides are consistent. -/
theorem solveLinearMulti_of_singular [DivisionRing F] [DecidableEq F]
    (A : Fin N → Fin N → F) (B : Fin M → Fin N → F)
    (hs : ¬ Function.Injective (fun x : Fin N → F ↦ fun i ↦ ∑ j, A i j * x j)) :
    solveLinearMulti A B = none := by
  cases he : solveLinearMulti A B with
  | none => rfl
  | some X =>
    exact (hs (injective_of_success (List.finRange N) (fun j i ↦ A i j) B X (by simp) he)).elim

/-- Solve a square system with one right-hand side. Return `none` if `A` is singular. -/
def solveLinear [Zero F] [Mul F] [Sub F] [Inv F] [DecidableEq F]
    (A : Fin N → Fin N → F) (b : Fin N → F) :
    Option (Fin N → F) :=
  (solveLinearMulti A (fun _ : Fin 1 ↦ b)).map (· 0)

/-- For an injective coefficient matrix, `solveLinear` recovers the given solution. -/
theorem solveLinear_spec [DivisionRing F] [DecidableEq F] (A : Fin N → Fin N → F) (b x : Fin N → F)
    (hinj : Function.Injective (fun y : Fin N → F ↦ fun i ↦ ∑ j, A i j * y j))
    (hs : ∀ i, ∑ j, A i j * x j = b i) :
    solveLinear A b = some x := by
  rw [solveLinear, solveLinearMulti_spec A _ (fun _ ↦ x) hinj (fun _ ↦ hs)]
  rfl

/-- A singular matrix yields no result for any right-hand side. -/
theorem solveLinear_of_singular [DivisionRing F] [DecidableEq F] (A : Fin N → Fin N → F)
    (b : Fin N → F)
    (hs : ¬ Function.Injective (fun x : Fin N → F ↦ fun i ↦ ∑ j, A i j * x j)) :
    solveLinear A b = none := by
  rw [solveLinear, solveLinearMulti_of_singular A _ hs]
  rfl

end DenseMatrix

end CompPoly
