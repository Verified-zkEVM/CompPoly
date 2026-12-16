/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CompPoly Contributors
-/
module

public import CompPoly.Fields.BN254.Fast
public import CompPoly.Fields.BLS12_381.Fast
public meta import CompPoly.Fields.Montgomery.DivstepDefs

/-!
# Signed-word divstep agreement regressions

Checks the sharp bounds of `gcdInnerFast_eq_gcdInner`, plus candidate agreement and
canonicality at concrete four-limb fields. Boundary guards also show that a round bound
alone does not suffice for arbitrary initial coefficients.
-/

public section

namespace CompPolyTests.MontgomeryDivstep

open Montgomery
open Montgomery.Native64x4

-- Sharp bound from the identity matrix: up to 62 divsteps stay exact (`2 ^ 62 * 1 < 2 ^ 63`).
example (a b : UInt64) :
    gcdInnerFast 62 a b 1 0 0 1 = gcdInner 62 a b 1 0 0 1 :=
  gcdInnerFast_eq_gcdInner (n := 1) (by decide) (by decide) (by decide)

-- Non-identity signed inputs at the same `2 ^ 62 < 2 ^ 63` limit (`2 ^ 31 * 2 ^ 31`).
example (a b : UInt64) :
    gcdInnerFast 31 a b (2 ^ 30) (-(2 ^ 30)) (-(2 ^ 30)) (2 ^ 30) =
      gcdInner 31 a b (2 ^ 30) (-(2 ^ 30)) (-(2 ^ 30)) (2 ^ 30) :=
  gcdInnerFast_eq_gcdInner (n := 2 ^ 31) (by decide) (by decide) (by decide)

-- Candidate agreement and canonicality at concrete four-limb fields.
example (x : Limbs4) :
    gcdInvCandidate BN254.scalarFieldSize
        (Mont64x4Field.modulusLimbs BN254.scalarFieldSize)
        (Mont64x4Field.montgomeryNegInv BN254.scalarFieldSize) x gcdInnerFast =
      gcdInvCandidate BN254.scalarFieldSize
        (Mont64x4Field.modulusLimbs BN254.scalarFieldSize)
        (Mont64x4Field.montgomeryNegInv BN254.scalarFieldSize) x gcdInner :=
  gcdInvCandidate_gcdInnerFast BN254.scalarFieldSize _ _ x

example (x : Limbs4) :
    (gcdInvCandidate BLS12_381.scalarFieldSize
        (Mont64x4Field.modulusLimbs BLS12_381.scalarFieldSize)
        (Mont64x4Field.montgomeryNegInv BLS12_381.scalarFieldSize) x gcdInnerFast).toNat <
      BLS12_381.scalarFieldSize :=
  gcdInvCandidate_gcdInnerFast_lt_modulus x

-- Boundary witnesses: the bound `2 ^ rounds * n < 2 ^ 63` is tight, and a round bound
-- alone does not suffice for arbitrary initial coefficients.
#guard gcdInnerFast 62 0 1 1 0 0 1 == gcdInner 62 0 1 1 0 0 1
#guard gcdInnerFast 63 0 1 1 0 0 1 != gcdInner 63 0 1 1 0 0 1
#guard gcdInnerFast 1 0 1 0 0 (2 ^ 62) 0 != gcdInner 1 0 1 0 0 (2 ^ 62) 0
#guard gcdInnerFast 0 0 1 (2 ^ 63) 0 0 1 != gcdInner 0 0 1 (2 ^ 63) 0 0 1

end CompPolyTests.MontgomeryDivstep
