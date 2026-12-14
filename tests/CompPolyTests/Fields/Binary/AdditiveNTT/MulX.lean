/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

meta import CompPoly.Fields.Binary.AdditiveNTT.MulX
meta import CompPoly.Fields.Binary.Tower.Concrete.Field
import CompPoly.Fields.Binary.AdditiveNTT.MulX
import CompPoly.Fields.Binary.Tower.Concrete.Field

/-!
# Multiplication by `X` over the four-element field

The tower generator `z` satisfies `z² + z = 1`, so `1, z` is a Cantor basis.
-/

namespace CompPolyTests.AdditiveNTTMulX

open AdditiveNTT.Coset ConcreteBinaryTower

private def z : ConcreteBTField 1 := Z 1

private def β (i : ℕ) : ConcreteBTField 1 := if i = 0 then 1 else z

private theorem cantor : IsCantor β 2 := by
  refine ⟨rfl, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  change Z (0 + 1) ^ 2 + Z 1 = 1
  rw [Z_square_eq 0 (getBTFResult 0).toConcreteBTFieldProps (getBTFResult 1).toConcreteBTFieldProps]
  decide +kernel

example : novelBasisRatio β 0 = 1 := novelBasisRatio_cantor cantor

-- Swapping the basis elements makes the column scale factor nontrivial.
#guard novelBasisMulXColumn (fun i => if i = 0 then z else 1) 2 1 == [(1, z), (2, z)]

-- In the next tower field, the generator has square 8 + 1 in binary coordinates.
#guard novelBasisRatio (fun i => if i = 0 then 1 else fromNat (k := 2) 4) 0 == fromNat 13

private def m : Fin (2 ^ 2) → ConcreteBTField 1 := ![1, z, 1, 0]

-- The carry from column one contributes to both rows one and two.
#guard List.ofFn (novelBasisMulXLin 2 β m) == [0, z + 1, z, 1]

-- The last column retains rows three and two and drops row four.
#guard List.ofFn (fun i => novelBasisMulXMatrix 2 β i 3) == [0, 0, 1, 1]

example (x : ConcreteBTField 1) :
    ∑ i : Fin (2 ^ 2), (novelBasisMulXMatrix 2 β).mulVec m i * novel β 2 i.val x =
      x * ∑ w : Fin (2 ^ 2), m w * novel β 2 w.val x :=
  novelBasisMulX_eval cantor.independent m rfl x

#guard (∑ i : Fin (2 ^ 2), (novelBasisMulXMatrix 2 β).mulVec m i * novel β 2 i.val z) ==
  z * ∑ w : Fin (2 ^ 2), m w * novel β 2 w.val z

example : novelBasisMulXMatrix 0 β 0 0 = 0 := by decide +kernel

example (x : ConcreteBTField 1) :
    ∑ i : Fin (2 ^ 0), (novelBasisMulXMatrix 0 β).mulVec 0 i * novel β 0 i.val x =
      x * ∑ w : Fin (2 ^ 0), 0 * novel β 0 w.val x :=
  novelBasisMulX_eval (β := β) (c := 0) (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) 0 rfl x

/--
info: 'AdditiveNTT.Coset.normalized_sq_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms normalized_sq_eq

/--
info: 'AdditiveNTT.Coset.novelBasisMulX_eval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms novelBasisMulX_eval

end CompPolyTests.AdditiveNTTMulX
