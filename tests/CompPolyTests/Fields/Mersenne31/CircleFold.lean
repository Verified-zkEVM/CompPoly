/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrien Lacombe
-/
module

public import CompPoly.Fields.Mersenne31.CircleFold
public import CompPoly.Univariate.Basic
public meta import CompPoly.Fields.Mersenne31.CircleFold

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
#guard foldFixture ⟨3, by decide, by decide⟩ #v[2, 3, 5, 7, 11, 13, 17, 19] ==
  #[1603060302, 169766485, 1441725715, 655273722]

end

end Mersenne31.Circle
