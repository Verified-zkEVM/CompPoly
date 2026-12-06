/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrien Lacombe
-/
module

public import CompPoly.Fields.Mersenne31.CircleFold
public import CompPoly.Univariate.Basic
public meta import CompPoly.Fields.Mersenne31.CircleFold
import Mathlib.Data.Matrix.Basic
meta import Mathlib.Data.Matrix.Basic
meta import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# M31 circle-to-line fold regressions
-/

public section

namespace Mersenne31.Circle

example (c : CanonicCoset) : Function.Injective c.circleDomain.linePointAt :=
  c.circleDomain.linePointAt_injective c.circleDomain_valid

example (c : CanonicCoset) (i : Fin c.circleDomain.halfCoset.size) :
    (c.circleDomain.halfCoset.pointAt i.val).y ≠ 0 :=
  c.circleDomain.halfPoint_y_ne_zero c.circleDomain_valid i

-- The correctness theorem has the same algebra assumptions as the executable fold.
example {R : Type*} [Ring R] [Algebra Field R] (D : CircleDomain) (hD : D.Valid)
    (α : R) (A B : Field → R) :
    D.foldCircleToLine α (Vector.ofFn fun j =>
      let p := D.pointAt j.val
      A p.x + algebraMap Field R p.y * B p.x) =
      Vector.ofFn fun i => 2 * (A (D.linePointAt i) + α * B (D.linePointAt i)) :=
  D.foldCircleToLine_eval hD α A B

-- Specialize the function-level identity to CompPoly polynomial evaluations.
example (D : CircleDomain) (hD : D.Valid) (α : Field) (A B : CompPoly.CPolynomial Field) :
    D.foldCircleToLine α (Vector.ofFn fun j =>
      let p := D.pointAt j.val
      A.eval p.x + p.y * B.eval p.x) =
      Vector.ofFn fun i => 2 * (A.eval (D.linePointAt i) + α * B.eval (D.linePointAt i)) :=
  D.foldCircleToLine_eval hD α (fun x => A.eval x) (fun x => B.eval x)

-- A projected line point is the x-coordinate of the circle-domain point at the same position.
example (D : CircleDomain) (i : Fin D.halfCoset.size) :
    D.linePointAt i = (D.pointAt i.val).x := by
  rw [D.linePointAt_def, CircleDomain.pointAt_def, D.indexAt_left i.val i.isLt,
    ← Coset.pointAt_def]

-- The entrywise formula needs neither validity nor polynomial inputs.
-- A constant input folds to twice the constant.
example {R : Type*} [Ring R] [Algebra Field R] (D : CircleDomain) (α c : R) (i : Nat)
    (hi : i < D.halfCoset.size) :
    (D.foldCircleToLine α (Vector.replicate D.size c))[i] = 2 * c := by
  simp only [CircleDomain.getElem_foldCircleToLine, Vector.getElem_replicate, sub_self,
    zero_mul, mul_zero, add_zero, two_mul]

-- These distinct pairs collide at exactly one challenge.
example (α : Field) : foldPair α 1 3 1 = foldPair α 1 2 1 ↔ α = -1 := by
  have hneg : foldPair (-1 : Field) 1 3 1 = foldPair (-1 : Field) 1 2 1 := by
    rw [foldPair_def, foldPair_def]
    simp only [inv_one, map_one, mul_one, neg_one_mul]
    abel
  constructor
  · intro h
    by_contra hne
    have he := eq_of_foldPair_eq_at_two_challenges (by decide : (1 : Field) ≠ 0) hne h hneg
    exact (by decide : (3 : Field) ≠ 2) he.1
  · rintro rfl
    exact hneg

meta section

/-- Apply the fold to literal vectors at a canonical log size. -/
private def foldFixture (c : CanonicCoset) (values : Vector Field (2 ^ c.logSize)) :
    Array Field :=
  (c.circleDomain.foldCircleToLine 5 (values.cast c.circleDomain_size.symm)).toArray

-- A constant evaluates to twice its value. Unequal inputs also check the sign at y = -1.
#guard foldFixture ⟨1, by decide, by decide⟩ #v[7, 7] == #[14]
#guard foldFixture ⟨1, by decide, by decide⟩ #v[3, 11] == #[54]

-- Pair positions (0,4), (1,5), (2,6), (3,7), using the respective first-half ordinates
-- 978592373, 1556715293, 1168891274, 590768354. Each output distinguishes its pair.
-- The expected values come from a separate Python model of STWO's definitions. It uses the
-- generator (2, 1268011823), the points of `Coset::half_odds(2)` followed by their conjugates,
-- and `f0 + 5 * f1` from `ibutterfly` with the inverse first-half ordinate.
#guard foldFixture ⟨3, by decide, by decide⟩ #v[2, 3, 5, 7, 11, 13, 17, 19] ==
  #[1603060302, 169766485, 1441725715, 655273722]

/-- Fold one pair of `2 × 2` matrices over the size-two canonical domain, whose ordinate is
`-1`, and list each output's entries. -/
private def foldMatrixFixture (α u v : Matrix (Fin 2) (Fin 2) Field) : List (List Field) :=
  let c : CanonicCoset := ⟨1, by decide, by decide⟩
  let values : Vector (Matrix (Fin 2) (Fin 2) Field) (2 ^ c.logSize) := #v[u, v]
  (c.circleDomain.foldCircleToLine α (values.cast c.circleDomain_size.symm)).toList.map
    fun M => [M 0 0, M 0 1, M 1 0, M 1 1]

-- The challenge multiplies on the left. With `α = E₁₂`, `u = E₂₁` and `v = 0`, the output is
-- `u - α u = E₂₁ - E₁₁`. Multiplying on the right would give `E₂₁ - E₂₂` instead.
#guard foldMatrixFixture !![0, 1; 0, 0] !![0, 0; 1, 0] 0 == [[-1, 0, 1, 0]]

end

end Mersenne31.Circle
