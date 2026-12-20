/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrien Lacombe
-/
module

public import CompPoly.Fields.Mersenne31.CircleFold
import Mathlib.Tactic.Ring

/-!
# Folding a canonical M31 line domain

The two halves of the projected line domain pair $x$ with $-x$. Doubling the underlying
circle point sends the pair to the coordinate $2x^2-1$ on the next smaller domain.
-/

public section

namespace Mersenne31.Circle.CanonicCoset

/-- The number of projected line points. -/
abbrev lineSize (c : CanonicCoset) := c.circleDomain.halfCoset.size

/-- Projecting one representative of each conjugate pair removes one power of two. -/
theorem lineSize_eq (c : CanonicCoset) : c.lineSize = 2 ^ (c.logSize - 1) := by
  simp only [lineSize, circleDomain_eq, CircleDomain.new_halfCoset, halfCoset_eq,
    Coset.halfOdds_eq, Coset.size_eq, Coset.new_logSize]

/-- The canonical coset one level below a foldable line domain. -/
def smaller (c : CanonicCoset) (h : 2 ≤ c.logSize) : CanonicCoset :=
  ⟨c.logSize - 1, by omega, by have := c.logSize_succ_le_logOrder; omega⟩

/-- Each fold removes one bit from the canonical circle log size. -/
@[simp] theorem smaller_logSize (c : CanonicCoset) (h : 2 ≤ c.logSize) :
    (c.smaller h).logSize = c.logSize - 1 := by rfl

/-- A line fold produces half as many evaluations. -/
theorem lineSize_eq_two_mul_smaller (c : CanonicCoset) (h : 2 ≤ c.logSize) :
    c.lineSize = 2 * (c.smaller h).lineSize := by
  rw [lineSize_eq, lineSize_eq]
  rw [smaller_logSize]
  conv_lhs => rw [show c.logSize - 1 = c.logSize - 1 - 1 + 1 by omega, pow_succ']

/-- The position of the first evaluation in a line-fold pair. -/
@[expose] def leftIndex (c : CanonicCoset) (h : 2 ≤ c.logSize) (i : Fin (c.smaller h).lineSize) :
    Fin c.lineSize :=
  ⟨i.val, by
    have := c.lineSize_eq_two_mul_smaller h
    have := i.isLt
    omega⟩

/-- The position of the evaluation at the opposite coordinate. -/
@[expose] def rightIndex (c : CanonicCoset) (h : 2 ≤ c.logSize) (i : Fin (c.smaller h).lineSize) :
    Fin c.lineSize :=
  ⟨(c.smaller h).lineSize + i.val, by
    have := c.lineSize_eq_two_mul_smaller h
    have := i.isLt
    omega⟩

/-- The half-coset index on the smaller domain doubles the original index. -/
private theorem smaller_index (c : CanonicCoset) (h : 2 ≤ c.logSize) (i : Nat) :
    (c.smaller h).halfCoset.indexAt i = c.halfCoset.indexAt i + c.halfCoset.indexAt i := by
  obtain ⟨n, hn, hb⟩ := c
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp only [smaller, halfCoset_eq, Coset.halfOdds_eq, Coset.indexAt_eq, Coset.new_initialIndex,
    Coset.new_stepSize, show n + 2 - 1 = n + 1 by omega, Nat.add_one_sub_one]
  rw [CirclePointIndex.subgroupGen_double (n + 2) (by omega),
    CirclePointIndex.subgroupGen_double n (by omega)]
  ring

/-- Advancing by half the line size adds the unique index of order two. -/
private theorem opposite_index (c : CanonicCoset) (h : 2 ≤ c.logSize) (i : Nat) :
    c.halfCoset.indexAt ((c.smaller h).lineSize + i) =
      c.halfCoset.indexAt i + ((2 ^ 30 : Nat) : CirclePointIndex) := by
  rw [lineSize_eq]
  simp only [smaller, halfCoset_eq, Coset.halfOdds_eq, Coset.indexAt_eq, Coset.new_initialIndex,
    Coset.new_stepSize, CirclePointIndex.subgroupGen_eq, Nat.cast_add, Nat.cast_pow,
    Nat.cast_ofNat, mul_add]
  have he : logOrder - (c.logSize - 1) + (c.logSize - 1 - 1) = 30 := by
    have := c.logSize_succ_le_logOrder
    unfold logOrder at *
    omega
  rw [← pow_add, he]
  ring

/-- The second half of a foldable canonical line lists the negatives of the first half. -/
theorem linePointAt_opposite (c : CanonicCoset) (h : 2 ≤ c.logSize)
    (i : Fin (c.smaller h).lineSize) :
    c.circleDomain.linePointAt (c.rightIndex h i) =
      -c.circleDomain.linePointAt (c.leftIndex h i) := by
  simp only [leftIndex, rightIndex, CircleDomain.linePointAt_def, circleDomain_eq,
    CircleDomain.new_halfCoset, Coset.pointAt_def, opposite_index, CirclePointIndex.toPoint_add,
    Point.add_x]
  have hh : CirclePointIndex.toPoint ((2 ^ 30 : Nat) : CirclePointIndex) = Point.antipode 0 := by
    rw [CirclePointIndex.toPoint_def]
    exact generator_half_order
  rw [hh]
  simp only [Point.antipode_x, Point.antipode_y, Point.zero_x, Point.zero_y, neg_zero,
    mul_neg, mul_one, mul_zero, sub_zero]

/-- The target coordinate at each output position is $2x^2-1$. -/
theorem linePointAt_smaller (c : CanonicCoset) (h : 2 ≤ c.logSize)
    (i : Fin (c.smaller h).lineSize) :
    (c.smaller h).circleDomain.linePointAt i =
      2 * (c.circleDomain.linePointAt (c.leftIndex h i)) ^ 2 - 1 := by
  simp only [leftIndex, CircleDomain.linePointAt_def, circleDomain_eq, CircleDomain.new_halfCoset,
    Coset.pointAt_def, smaller_index, CirclePointIndex.toPoint_add, Point.add_x]
  let p := CirclePointIndex.toPoint (c.halfCoset.indexAt i.val)
  change p.x * p.x - p.y * p.y = 2 * p.x ^ 2 - 1
  have hp := p.onCircle
  change p.x ^ 2 + p.y ^ 2 = 1 at hp
  rw [← hp]
  ring

/-- The two fold positions are exactly the preimages of the smaller line coordinate under
$x \mapsto 2x^2-1$. -/
theorem linePointAt_double_eq_iff (c : CanonicCoset) (h : 2 ≤ c.logSize) (j : Fin c.lineSize)
    (i : Fin (c.smaller h).lineSize) :
    2 * (c.circleDomain.linePointAt j) ^ 2 - 1 = (c.smaller h).circleDomain.linePointAt i ↔
      j = c.leftIndex h i ∨ j = c.rightIndex h i := by
  rw [c.linePointAt_smaller h i, sub_left_inj, mul_right_inj' (char_neq_2 (F := Field)),
    sq_eq_sq_iff_eq_or_eq_neg, ← c.linePointAt_opposite h i]
  simp only [(c.circleDomain.linePointAt_injective c.circleDomain_valid).eq_iff]

/-- The target position of a source index in a canonical line fold. -/
def parentIndex (c : CanonicCoset) (h : 2 ≤ c.logSize) (j : Fin c.lineSize) :
    Fin (c.smaller h).lineSize :=
  if hj : j.val < (c.smaller h).lineSize then ⟨j.val, hj⟩
  else ⟨j.val - (c.smaller h).lineSize, by
    have := c.lineSize_eq_two_mul_smaller h
    have := j.isLt
    omega⟩

/-- Looking up the parent index gives the doubled source coordinate. -/
theorem linePointAt_parentIndex (c : CanonicCoset) (h : 2 ≤ c.logSize) (j : Fin c.lineSize) :
    (c.smaller h).circleDomain.linePointAt (c.parentIndex h j) =
      2 * (c.circleDomain.linePointAt j) ^ 2 - 1 := by
  symm
  apply (c.linePointAt_double_eq_iff h j _).mpr
  by_cases hj : j.val < (c.smaller h).lineSize
  · left
    apply Fin.ext
    simp only [parentIndex, dite_eq_left hj, leftIndex]
  · right
    apply Fin.ext
    simp only [parentIndex, dite_eq_right hj, rightIndex]
    omega

/-- The first coordinate of each pair is nonzero, including in the last two-point fold. -/
theorem linePointAt_ne_zero (c : CanonicCoset) (h : 2 ≤ c.logSize)
    (i : Fin (c.smaller h).lineSize) :
    c.circleDomain.linePointAt (c.leftIndex h i) ≠ 0 := by
  intro hz
  have he := c.linePointAt_opposite h i
  rw [hz, neg_zero, ← hz] at he
  have hj := congrArg Fin.val (c.circleDomain.linePointAt_injective c.circleDomain_valid he)
  change (c.smaller h).lineSize + i.val = i.val at hj
  have := i.isLt
  omega

/-- Fold evaluations on a canonical line to evaluations on the next smaller line. -/
def foldLine {R : Type*} [Ring R] [Algebra Field R] (c : CanonicCoset) (h : 2 ≤ c.logSize)
    (α : R) (values : Vector R c.lineSize) : Vector R (c.smaller h).lineSize :=
  Vector.ofFn fun i =>
    let l := c.leftIndex h i
    foldPair α (c.circleDomain.linePointAt l) values[l.val] values[(c.rightIndex h i).val]

/-- A folded entry uses the first-half x-coordinate and the two corresponding input values. -/
@[simp] theorem getElem_foldLine {R : Type*} [Ring R] [Algebra Field R] (c : CanonicCoset)
    (h : 2 ≤ c.logSize) (α : R) (values : Vector R c.lineSize) (k : Nat)
    (hk : k < (c.smaller h).lineSize) :
    (c.foldLine h α values)[k] = foldPair α (c.circleDomain.linePointAt (c.leftIndex h ⟨k, hk⟩))
      values[(c.leftIndex h ⟨k, hk⟩).val] values[(c.rightIndex h ⟨k, hk⟩).val] := by
  simp only [foldLine, Vector.getElem_ofFn]

/-- For $z=2x^2-1$, samples of $A(z)+xB(z)$ fold to samples of $2(A(z)+\alpha B(z))$
on the smaller canonical line in traversal order. -/
theorem foldLine_eval {R : Type*} [Ring R] [Algebra Field R] (c : CanonicCoset)
    (h : 2 ≤ c.logSize) (α : R) (A B : Field → R) :
    c.foldLine h α (Vector.ofFn fun i =>
      let x := c.circleDomain.linePointAt i
      let z := 2 * x ^ 2 - 1
      A z + algebraMap Field R x * B z) =
      Vector.ofFn fun i =>
        let z := (c.smaller h).circleDomain.linePointAt i
        2 * (A z + α * B z) := by
  apply Vector.ext
  intro k hk
  let i : Fin (c.smaller h).lineSize := ⟨k, hk⟩
  simp only [getElem_foldLine, Vector.getElem_ofFn]
  rw [c.linePointAt_opposite h i, neg_sq, ← c.linePointAt_smaller h i]
  exact foldPair_eval α _ _ _ (c.linePointAt_ne_zero h i)

end Mersenne31.Circle.CanonicCoset
