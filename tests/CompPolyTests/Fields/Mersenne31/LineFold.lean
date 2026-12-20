/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrien Lacombe
-/
module

public import CompPoly.Fields.Mersenne31.LineFold
public meta import CompPoly.Fields.Mersenne31.LineFold
import Mathlib.Data.Set.Card

/-!
# Canonical M31 line-fold regressions
-/

public section

namespace Mersenne31.Circle

-- At the largest supported canonical size the output length follows symbolically.
example : let c : CanonicCoset := ⟨30, by decide, by decide⟩
    (c.smaller (by decide)).lineSize = 2 ^ 28 := by
  intro c
  rw [CanonicCoset.lineSize_eq, CanonicCoset.smaller_logSize]
  rfl

-- Every target has exactly two source positions, including in the final fold to a singleton.
example (c : CanonicCoset) (h : 2 ≤ c.logSize) (i : Fin (c.smaller h).lineSize) :
    {j : Fin c.lineSize | 2 * (c.circleDomain.linePointAt j) ^ 2 - 1 =
      (c.smaller h).circleDomain.linePointAt i}.ncard = 2 := by
  have hf : {j : Fin c.lineSize | 2 * (c.circleDomain.linePointAt j) ^ 2 - 1 =
      (c.smaller h).circleDomain.linePointAt i} = {c.leftIndex h i, c.rightIndex h i} := by
    ext j
    exact c.linePointAt_double_eq_iff h j i
  rw [hf]
  apply Set.ncard_pair
  intro he
  have hv := congrArg Fin.val he
  change i.val = (c.smaller h).lineSize + i.val at hv
  have := i.isLt
  omega

-- Specialize to constant components in an arbitrary value algebra.
example {R : Type*} [Ring R] [Algebra Field R] (c : CanonicCoset) (h : 2 ≤ c.logSize)
    (α a b : R) :
    c.foldLine h α (Vector.ofFn fun i => a + algebraMap Field R (c.circleDomain.linePointAt i) * b)
      = Vector.ofFn (fun _ => 2 * (a + α * b)) :=
  c.foldLine_eval h α (fun _ => a) (fun _ => b)

meta section

-- The second half repeats the first half's parent positions in the same order.
#guard (let c : CanonicCoset := ⟨3, by decide, by decide⟩
  List.ofFn fun j : Fin c.lineSize => (c.parentIndex (by decide) j).val) == [0, 1, 0, 1]

/-- Fold eight circle evaluations to a singleton, recording both line rounds. -/
private def foldRounds : Array Field × Array Field := Id.run do
  let c : CanonicCoset := ⟨3, by decide, by decide⟩
  let values : Vector Field (2 ^ c.logSize) := #v[2, 3, 5, 7, 11, 13, 17, 19]
  let line := c.circleDomain.foldCircleToLine 5 (values.cast c.circleDomain_size.symm)
  let pair := c.foldLine (by decide) 7 line
  let last := (c.smaller (by decide)).foldLine (by rw [CanonicCoset.smaller_logSize]; decide)
    11 pair
  return (pair.toArray, last.toArray)

-- Reference values use the generator (2, 1268011823) and arithmetic modulo 2^31 - 1.
-- The four-point line pairs positions (0,2) and (1,3) before the final two-point fold.
#guard foldRounds == (#[822684212, 115843282], #[522873320])

end

end Mersenne31.Circle
