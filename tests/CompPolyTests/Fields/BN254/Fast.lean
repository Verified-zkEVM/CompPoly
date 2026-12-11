/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Georgios Raikos
-/
module

public meta import CompPoly.Fields.BN254.Fast

/-!
# Fast BN254 Scalar Field Tests

Regression checks for the executable four-limb Montgomery representation: the stored
residues, literal round trips, the field operations, the checked binary-GCD inversion, and
agreement with the canonical `BN254.ScalarField` model through `toField`.
-/

public meta section

namespace BN254.Fast

open BN254 (scalarFieldSize)
open Montgomery.Native64x4

set_option maxRecDepth 4000

-- Stored Montgomery residues.
#guard (0 : ScalarField).val = Limbs4.zero
#guard (1 : ScalarField).val = Mont64x4Field.rModModulus scalarFieldSize

-- Numeric literals reduce modulo the prime; `toNat` exits Montgomery form.
#guard (37 : ScalarField).toNat = 37
#guard (scalarFieldSize : ScalarField).toNat = 0
#guard (scalarFieldSize + 37 : ScalarField).toNat = 37

-- Addition (with and without wraparound).
#guard ((scalarFieldSize - 1 : ScalarField) + 2).toNat = 1
#guard ((scalarFieldSize - 1 : ScalarField) + (scalarFieldSize - 1 : ScalarField)).toNat
  = scalarFieldSize - 2

-- Subtraction (with and without borrow).
#guard ((9 : ScalarField) - 5).toNat = 4
#guard ((5 : ScalarField) - 9).toNat = scalarFieldSize - 4

-- Negation.
#guard (-(0 : ScalarField)).toNat = 0
#guard (-(1 : ScalarField)).toNat = scalarFieldSize - 1

-- Multiplication and squaring (`(-1) * (-1) = 1`).
#guard ((scalarFieldSize - 1 : ScalarField) * (scalarFieldSize - 1 : ScalarField)).toNat = 1
#guard ((12345 : ScalarField) * 12345).toNat = 152399025
#guard (0 : ScalarField).square = (0 : ScalarField)
#guard (1 : ScalarField).square = (1 : ScalarField)
#guard (scalarFieldSize - 1 : ScalarField).square.toNat = 1
#guard (12345 : ScalarField).square = (12345 : ScalarField) * 12345
#guard (2 ^ 200 + 12345 : ScalarField).square = (2 ^ 200 + 12345 : ScalarField) * (2 ^ 200 + 12345)
#guard (2 ^ 200 + 12345 : ScalarField).square.toField =
  (2 ^ 200 + 12345 : BN254.ScalarField) * (2 ^ 200 + 12345)

-- Exponentiation, including agreement with the canonical field.
#guard ((37 : ScalarField) ^ 0).toNat = 1
#guard ((37 : ScalarField) ^ 1).toNat = 37
#guard ((123456789 : ScalarField) ^ 17).toField = ((123456789 : BN254.ScalarField) ^ 17)
#guard ((123456789 : ScalarField) ^ 255).toField = ((123456789 : BN254.ScalarField) ^ 255)

-- Fermat inversion and division (`0⁻¹ = 0`, `x⁻¹ * x = 1`, `x / x = 1`).
#guard ((0 : ScalarField)⁻¹).toNat = 0
#guard ((37 : ScalarField)⁻¹ * 37).toNat = 1
#guard ((37 : ScalarField) / 37).toNat = 1
#guard ((37 : ScalarField)⁻¹).toField = ((37 : BN254.ScalarField)⁻¹)
#guard ((37 : ScalarField) ^ (-3 : Int)).toField = ((37 : BN254.ScalarField) ^ (-3 : Int))

-- The checked binary-GCD inversion agrees with the Fermat inverse; the raw-candidate guard
-- detects a silent fallback (`invGcd = ⁻¹` alone cannot: a miss just takes the slow path).
-- It builds the candidate with `gcdInnerFast`, the divstep kernel `invGcdRaw` runs.
#guard ((37 : ScalarField).invGcd * 37).toNat = 1
#guard ((scalarFieldSize - 1 : ScalarField).invGcd).toField
  = ((scalarFieldSize - 1 : BN254.ScalarField)⁻¹)
#guard ((2 ^ 200 + 12345 : ScalarField).invGcd).toField = ((2 ^ 200 + 12345 : BN254.ScalarField)⁻¹)
#guard (987654321 : ScalarField).invGcd.toField = ((987654321 : BN254.ScalarField)⁻¹)
#guard (37 : ScalarField).invGcd.val
  = gcdInvCandidate scalarFieldSize (Mont64x4Field.modulusLimbs scalarFieldSize)
      (Mont64x4Field.montgomeryNegInv scalarFieldSize) (37 : ScalarField).val
      Montgomery.gcdInnerFast

-- The Fermat fallback, exercised directly (the fast path never takes it).
#guard montPow (Mont64x4Field.modulusLimbs scalarFieldSize)
    (Mont64x4Field.montgomeryNegInv scalarFieldSize) (Mont64x4Field.rModModulus scalarFieldSize)
    (37 : ScalarField).val (scalarFieldSize - 2)
  = ((37 : ScalarField)⁻¹).val

-- Signed-word divsteps agree with the integer kernel at carry/sign boundaries.
#guard ([0, 1, 0x8000000000000000, 0xffffffffffffffff] : List UInt64).all fun a ↦
  ([1, 0x7fffffffffffffff, 0xffffffffffffffff] : List UInt64).all fun b ↦
    Montgomery.gcdInnerFast 31 a b 1 0 0 1 ==
      Montgomery.gcdInner 31 a b 1 0 0 1

end BN254.Fast
