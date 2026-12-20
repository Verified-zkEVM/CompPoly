/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrien Lacombe
-/
module

public import CompPoly.Fields.Mersenne31.Circle
import Mathlib.Tactic.NoncommRing

/-!
# M31 circle-to-line fold

A valid domain pairs each first-half point with its conjugate. Projecting one point per
pair to its x-coordinate gives the line domain. The fold uses the unnormalized inverse
butterfly from STWO, with inputs in CompPoly's half-then-conjugate order.
-/

public section

namespace Mersenne31.Circle

/-- Unnormalized inverse butterfly at a base-field coordinate, with the challenge on the left. -/
def foldPair {R : Type*} [Ring R] [Algebra Field R] (α : R) (t : Field) (u v : R) : R :=
  (u + v) + α * ((u - v) * algebraMap Field R t⁻¹)

/-- The entrywise formula for arbitrary evaluations at opposite coordinates. -/
theorem foldPair_def {R : Type*} [Ring R] [Algebra Field R] (α : R) (t : Field) (u v : R) :
    foldPair α t u v = (u + v) + α * ((u - v) * algebraMap Field R t⁻¹) := by rfl

/-- The embedded coordinate cancels its inverse across an arbitrary algebra element. -/
private theorem cancel_coordinate {R : Type*} [Ring R] [Algebra Field R]
    (t : Field) (ht : t ≠ 0) (r : R) :
    algebraMap Field R t * (r * algebraMap Field R t⁻¹) = r := by
  rw [← mul_assoc, Algebra.commutes t r, mul_assoc, ← map_mul, mul_inv_cancel₀ ht,
    map_one, mul_one]

/-- At the positive coordinate the unnormalized butterfly returns twice its first input. -/
theorem foldPair_at_coordinate {R : Type*} [Ring R] [Algebra Field R]
    (t : Field) (ht : t ≠ 0) (u v : R) :
    foldPair (algebraMap Field R t) t u v = 2 * u := by
  rw [foldPair_def, cancel_coordinate t ht, two_mul]
  abel

/-- At the negative coordinate the unnormalized butterfly returns twice its second input. -/
theorem foldPair_at_neg_coordinate {R : Type*} [Ring R] [Algebra Field R]
    (t : Field) (ht : t ≠ 0) (u v : R) :
    foldPair (algebraMap Field R (-t)) t u v = 2 * v := by
  rw [foldPair_def, map_neg, neg_mul, cancel_coordinate t ht, two_mul]
  abel

/-- The butterfly recovers the even and odd components, both scaled by two. -/
theorem foldPair_eval {R : Type*} [Ring R] [Algebra Field R] (α a b : R) (t : Field)
    (ht : t ≠ 0) : foldPair α t (a + algebraMap Field R t * b) (a + algebraMap Field R (-t) * b) =
      2 * (a + α * b) := by
  simp only [foldPair, map_neg]
  calc
    _ = 2 * (a + α * ((algebraMap Field R t * b) * algebraMap Field R t⁻¹)) := by noncomm_ring
    _ = _ := by rw [mul_assoc (algebraMap Field R t), cancel_coordinate t ht]

namespace CircleDomain

/-- The projected line domain, in first-half traversal order. -/
def linePointAt (D : CircleDomain) (i : Fin D.halfCoset.size) : Field :=
  (D.halfCoset.pointAt i.val).x

/-- A projected line point is the x-coordinate of the first-half point at the same position. -/
theorem linePointAt_def (D : CircleDomain) (i : Fin D.halfCoset.size) :
    D.linePointAt i = (D.halfCoset.pointAt i.val).x := by rfl

/-- A valid half coset contains no conjugate pair, including self-conjugate points. -/
private theorem halfPoint_ne_neg (D : CircleDomain) (hD : D.Valid)
    (i j : Fin D.halfCoset.size) : D.halfCoset.pointAt i.val ≠ -D.halfCoset.pointAt j.val := by
  intro h
  apply ((valid_iff D).mp hD).2 i j
  apply CirclePointIndex.toPoint_injective
  simpa only [Coset.pointAt_def, CirclePointIndex.toPoint_neg] using h

/-- Each first-half ordinate is invertible in M31. -/
theorem halfPoint_y_ne_zero (D : CircleDomain) (hD : D.Valid) (i : Fin D.halfCoset.size) :
    (D.halfCoset.pointAt i.val).y ≠ 0 := by
  intro hy
  apply halfPoint_ne_neg D hD i i
  apply Point.ext
  · exact (Point.conjugate_x _).symm
  · rw [Point.conjugate_y, hy, neg_zero]

/-- Distinct first-half positions give distinct projected line points. -/
theorem linePointAt_injective (D : CircleDomain) (hD : D.Valid) :
    Function.Injective D.linePointAt := by
  intro i j h
  rcases Point.eq_or_eq_neg_of_x_eq h with he | he
  · exact D.halfCoset.pointAt_injective ((valid_iff D).mp hD).1 he
  · exact (halfPoint_ne_neg D hD i j he).elim

/-- The projected line domain has one point per conjugate pair. -/
theorem card_range_linePointAt (D : CircleDomain) (hD : D.Valid) :
    Nat.card (Set.range D.linePointAt) = D.halfCoset.size := by
  simpa only [Nat.card_fin] using Nat.card_range_of_injective (D.linePointAt_injective hD)

/-- Fold the two evaluations at each conjugate pair with challenge `α`.
Output `i` is `(u + v) + α * ((u - v) * y⁻¹)`. Here `u` is the first-half value at position `i`
and `y` is the ordinate of its point. The value `v` sits at the conjugate position
`D.halfCoset.size + i`. The ordinate is inverted in M31 before it is embedded into the value
algebra. -/
def foldCircleToLine {R : Type*} [Ring R] [Algebra Field R] (D : CircleDomain)
    (α : R) (values : Vector R D.size) : Vector R D.halfCoset.size :=
  Vector.ofFn fun i =>
    have hi := i.isLt
    have hs := D.size_eq_two_mul_halfSize
    let u := values[i.val]'(by omega)
    let v := values[D.halfCoset.size + i.val]'(by omega)
    let y := (D.halfCoset.pointAt i.val).y
    foldPair α y u v

/-- Each folded value combines the first-half value at position `i` with its conjugate value
at position `D.halfCoset.size + i`, dividing their difference by the first-half ordinate. -/
@[simp]
theorem getElem_foldCircleToLine {R : Type*} [Ring R] [Algebra Field R] (D : CircleDomain)
    (α : R) (values : Vector R D.size) (i : Nat) (hi : i < D.halfCoset.size) :
    (D.foldCircleToLine α values)[i] =
      (values[i]'(by have := D.size_eq_two_mul_halfSize; omega) +
          values[D.halfCoset.size + i]'(by have := D.size_eq_two_mul_halfSize; omega)) +
        α * ((values[i]'(by have := D.size_eq_two_mul_halfSize; omega) -
            values[D.halfCoset.size + i]'(by have := D.size_eq_two_mul_halfSize; omega)) *
          algebraMap Field R (D.halfCoset.pointAt i).y⁻¹) := by
  simp only [foldCircleToLine, foldPair, Vector.getElem_ofFn]

/-- Folding evaluations of $A(x) + y B(x)$ gives evaluations of $2 (A(x) + \alpha B(x))$.
Taking `A` and `B` to be polynomial evaluations gives the polynomial fold identity. -/
theorem foldCircleToLine_eval {R : Type*} [Ring R] [Algebra Field R] (D : CircleDomain)
    (hD : D.Valid) (α : R) (A B : Field → R) :
    D.foldCircleToLine α (Vector.ofFn fun j =>
      let p := D.pointAt j.val
      A p.x + algebraMap Field R p.y * B p.x) =
      Vector.ofFn fun i => 2 * (A (D.linePointAt i) + α * B (D.linePointAt i)) := by
  apply Vector.ext
  intro k hk
  let p := D.halfCoset.pointAt k
  have hl : D.pointAt k = p := by
    rw [pointAt_def, indexAt_left D k hk, ← Coset.pointAt_def]
  have hr : D.pointAt (D.halfCoset.size + k) = -p := by
    rw [pointAt_def, indexAt_right, CirclePointIndex.toPoint_neg, ← Coset.pointAt_def]
  simpa only [foldCircleToLine, Vector.getElem_ofFn, hl, hr, Point.conjugate_x,
    Point.conjugate_y, linePointAt] using
    foldPair_eval α (A p.x) (B p.x) p.y (D.halfPoint_y_ne_zero hD ⟨k, hk⟩)

end CircleDomain

end Mersenne31.Circle
