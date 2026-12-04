/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Schleicher
-/
module

public meta import CompPoly.Fields.Binary.BF64
public import CompPoly.Fields.Binary.BF64

/-!
# `GF(2^64)` and `GF(2^192)` regression tests

Differential vectors for the polynomial-basis `GF(2^64)` of
`CompPoly/Fields/Binary/BF64/` and its cubic extension, plus guards that the definitions
are not degenerate.

The vectors are independently produced reference values for this modulus and basis. They
are what distinguishes a correct port from a plausible one: a wrong modulus, a wrong
reduction constant, or a wrong extension coefficient vector all compile cleanly and
silently give a *different* field, but fail these.

Base-field vectors are checked twice. `decide +kernel` makes the kernel evaluate the
specification's carry-less product and reduction. `#guard` runs the *compiled* arithmetic at
elaboration time, which the `@[csimp]` lemmas of `CompPoly.Fields.Binary.BF64.Impl` route
through the word kernel `BF64.Fast`. The compiled checks cover products, squares, inverses
and powers on fixed vectors, operands at and above `2 ^ 63`, the reduction boundary, and
pseudo-random operands compared with the specification. The vectors come from an independent
bitwise carry-less multiplication and reduction. Extension vectors also use `#guard`,
following `CompPolyTests.Fields.Extension`: a `Field` instance that regressed to
noncomputable would fail the build rather than pass silently.
-/

public meta section

namespace CompPolyTests.Fields.Binary.BF64Poly

open _root_.BF64

/-! ## Base-field differential vectors -/

/-- Reference `(a, b, a * b)` triples for `GF(2^64)` multiplication. -/
def multiplicationVectors : List (BitVec 64 × BitVec 64 × BitVec 64) :=
  [(0x01090913877ed8ed, 0x66ab35ac2768468f, 0x50c4519dc383744a),
   (0xa7715ae18f12a3b5, 0x05743059f43fa4f5, 0xeb64cd9cd9cda6df),
   (0xbd3efb4705e79ddd, 0x3aff618604de4ae0, 0xc3d7a95fa9cb59bb)]

/-- Multiplication agrees with the reference on every vector.

This also pins computability: the kernel has to evaluate the carry-less product and the
reduction to check it. -/
theorem multiplication_matches_reference :
    multiplicationVectors.all
      (fun v => reduce (BinaryField.carryLessMul (w := 128) v.1 v.2.1) == v.2.2) = true := by
  decide +kernel

/-! ## Compiled base-field arithmetic

These `#guard`s run the compiled instances, which call the word kernel `BF64.Fast`.
-/

section Compiled

/-- An element from its polynomial-basis word. -/
private def w (u : UInt64) : _root_.BF64 := ofUInt64 u

/-- The specification product on words: `BF64.reduce` of the bit-vector carry-less product.
No `@[csimp]` lemma replaces `reduce` or `carryLessMul`, so this runs the specification. -/
private def specMul (a b : UInt64) : UInt64 :=
  UInt64.ofBitVec (reduce (BinaryField.carryLessMul (w := 128) a.toBitVec b.toBitVec))

/-- `acc * base ^ e` by a binary ladder of `specMul`, reading `fuel` bits of `e`. -/
private def specPowGo (acc base : UInt64) (e : ℕ) : ℕ → UInt64
  | 0 => acc
  | fuel + 1 =>
    specPowGo (if e % 2 = 1 then specMul acc base else acc) (specMul base base) (e / 2) fuel

/-- Specification inversion: `a ^ (2 ^ 64 - 2)`, which is zero at zero. -/
private def specInv (a : UInt64) : UInt64 := specPowGo 1 a (2 ^ 64 - 2) 64

-- The reference products agree with the compiled product.
#guard multiplicationVectors.all fun v ↦
  (w (UInt64.ofBitVec v.1) * w (UInt64.ofBitVec v.2.1)).toBitVec == v.2.2

-- Products: the reduction boundary `X^63 * X = X^4 + X^3 + X + 1`, and operands at and above
-- `2 ^ 63`, where the carry-less product reaches bit 126
#guard w 0x8000000000000000 * w 2 == w 0x1B
#guard w 2 * w 0x8000000000000000 == w 0x1B
#guard w 0xFFFFFFFFFFFFFFFF * w 0xFFFFFFFFFFFFFFFF == w 0x5555555555555513
#guard w 0x8000000000000000 * w 0x8000000000000000 == w 0xc00000000000005a
#guard w 0xDEADBEEFCAFEBABE * w 0xFEDCBA9876543210 == w 0x9a12ad1449a393f2
#guard w 0xF000000000000000 * w 0xF000000000000001 == w 0xf700000000000041
#guard w 0x8000000000000001 * w 0xC000000000000003 == w 0xe00000000000006f
#guard w 0xDEADBEEFCAFEBABE * 0 == 0
#guard w 0xDEADBEEFCAFEBABE * 1 == w 0xDEADBEEFCAFEBABE

-- The word reduction on the boundary words, against the specification's reduction
#guard [(0, 0x8000000000000000), (0, 0xF000000000000000), (0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF),
    (0x123456789ABCDEF0, 1), (0xFFFFFFFFFFFFFFFF, 0)].all fun (lo, hi) ↦
  (Fast.reduce lo hi).toBitVec == reduce (BitVec.ofNat 128 (lo.toNat + hi.toNat * 2 ^ 64))

-- Squares, through the named repeated squaring
#guard powTwoPow (w 0xFFFFFFFFFFFFFFFF) 1 == w 0x5555555555555513
#guard powTwoPow (w 0x8000000000000000) 1 == w 0xc00000000000005a
#guard powTwoPow (w 0xDEADBEEFCAFEBABE) 1 == w 0x3c5efe39f55f5e12
#guard powTwoPow (w 0xF0F0F0F0F0F0F0F0) 1 == w 0x5207520752075241
-- `X ^ (2 ^ 6) = X ^ 64 = X^4 + X^3 + X + 1`
#guard powTwoPow (w 2) 6 == w 0x1B
-- Raising to `2 ^ 64` is the identity on `GF(2^64)`
#guard powTwoPow (w 0xDEADBEEFCAFEBABE) 64 == w 0xDEADBEEFCAFEBABE

-- Inverses, including zero and one
#guard (w 2)⁻¹ == w 0x800000000000000d
#guard (w 0x8000000000000000)⁻¹ == w 0xe38e38e38e38e386
#guard (w 0xFFFFFFFFFFFFFFFF)⁻¹ == w 0x1d3a74e9d3a74e9c
#guard (w 0xDEADBEEFCAFEBABE)⁻¹ == w 0x83958a61cc075a9f
#guard (w 0x1B)⁻¹ == w 0x71c71c71c71c71c3
#guard (0 : _root_.BF64)⁻¹ == 0
#guard (1 : _root_.BF64)⁻¹ == 1
#guard w 0x1B / w 0x1B == 1

-- Powers
#guard w 0xDEADBEEFCAFEBABE ^ 0x123456789 == w 0xdf1252e4a3ba80b7
#guard w 2 ^ 64 == w 0x1B
#guard w 0xDEADBEEFCAFEBABE ^ 0 == 1
#guard w 0xDEADBEEFCAFEBABE ^ 1 == w 0xDEADBEEFCAFEBABE
#guard w 0xDEADBEEFCAFEBABE ^ (2 ^ 64 - 1) == 1
#guard w 0xDEADBEEFCAFEBABE ^ (2 ^ 64 - 2) == (w 0xDEADBEEFCAFEBABE)⁻¹
#guard w 2 ^ (64 : ℤ) == w 0x1B
#guard w 0xDEADBEEFCAFEBABE ^ (-1 : ℤ) == (w 0xDEADBEEFCAFEBABE)⁻¹
#guard w 0xDEADBEEFCAFEBABE ^ (-(2 ^ 64 - 1) : ℤ) == 1

-- Addition
#guard w 0xDEADBEEFCAFEBABE + w 0xDEADBEEFCAFEBABE == 0
#guard w 0xF0F0F0F0F0F0F0F0 + w 0x0F0F0F0F0F0F0F0F == w 0xFFFFFFFFFFFFFFFF

/-- `n` pseudo-random words from an xorshift generator. -/
private def randomWords (seed : UInt64) (n : ℕ) : Array UInt64 := Id.run do
  let mut x := seed
  let mut out := #[]
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    out := out.push x
  return out

/-- Pseudo-random operands, about half of them at or above `2 ^ 63`. -/
private def randomOperands : Array UInt64 := randomWords 0x9E3779B97F4A7C15 256

-- The compiled product and square agree with the specification on random operands.
#guard (randomOperands.zip randomOperands.reverse).all fun (a, b) ↦
  (w a * w b).toUInt64 == specMul a b
#guard randomOperands.all fun a ↦ (powTwoPow (w a) 1).toUInt64 == specMul a a
#guard randomOperands.all fun a ↦ Fast.square a == Fast.mul a a

-- Inverses and powers agree with the specification on a few random operands.
#guard (randomOperands.extract 0 8).all fun a ↦ (w a)⁻¹.toUInt64 == specInv a
#guard (randomOperands.extract 8 16).all fun a ↦
  (w a ^ 0xABCDEF12345).toUInt64 == specPowGo 1 a 0xABCDEF12345 44

end Compiled

/-! ## Finiteness without runtime enumeration -/

example : Finite _root_.BF64 := inferInstance
example : Finite Ext3 := inferInstance
example : Nat.card _root_.BF64 = 2 ^ 64 := nat_card_bf64
example : Nat.card Ext3 = 2 ^ 192 := nat_card_ext3

example : True := by
  fail_if_success
    let _ : Fintype _root_.BF64 := inferInstance
  fail_if_success
    let _ : Fintype Ext3 := inferInstance
  trivial

example [Fintype _root_.BF64] : Fintype.card _root_.BF64 = 2 ^ 64 := card_bf64
example [Fintype Ext3] : Fintype.card Ext3 = 2 ^ 192 := card_ext3

/-! ## Non-vacuity guards -/

/-- The polynomial element `X`, encoded by bit one, is not zero. -/
theorem generator_ne_zero : (ofBitVec (2#64)) ≠ 0 := by decide +kernel

/-- The polynomial element `X` is distinct from the constant polynomial one. -/
theorem generator_ne_one : (ofBitVec (2#64)) ≠ 1 := by decide +kernel

/-- Multiplication by one is the identity on a sample element, so `reduce` is not
collapsing everything to a constant. -/
theorem one_mul_sample :
    ((1 : _root_.BF64) * ofBitVec (0x01090913877ed8ed#64)) =
      ofBitVec (0x01090913877ed8ed#64) := by
  rw [_root_.BF64.mul_def]; decide +kernel

/-- A product that genuinely wraps: the reduction is exercised, not bypassed.
`x^63 * x = x^64 ≡ x^4 + x^3 + x + 1 = 0x1B`. -/
theorem reduction_is_exercised :
    (ofBitVec (0x8000000000000000#64) * ofBitVec (2#64)) = ofBitVec (0x1B#64) := by
  rw [_root_.BF64.mul_def]; decide +kernel

/-! ## Extension-field vectors

These use `#guard`, which runs the *compiled* arithmetic, so they fail the build if an
instance ever regresses to noncomputable.
-/

section Vectors

open CompPoly.Extension

private def limbs (c0 c1 c2 : BitVec 64) : Ext3 :=
  Ext.ofFn (fun i => ofBitVec (if (i : ℕ) = 0 then c0 else if (i : ℕ) = 1 then c1 else c2))

/-- The adjoined root `y`. -/
private def y : Ext3 := limbs 0 1 0

-- The defining relation `y^3 = y + 1`.
#guard y * y * y == y + 1

-- First reference vector: a product and a square.
#guard limbs 0x950e87d7f5606615 0x2c61275c9e6b6cf8 0x1f00bca0042db923
         * limbs 0x6dbca290a9eab706 0x4c10a4fe30cffdda 0xf26fff4cc4fd394d
       == limbs 0x888a0fc35abaf5f6 0x68a84cbc132b0649 0x9fdeaf613003cabe

#guard limbs 0x950e87d7f5606615 0x2c61275c9e6b6cf8 0x1f00bca0042db923
         * limbs 0x950e87d7f5606615 0x2c61275c9e6b6cf8 0x1f00bca0042db923
       == limbs 0x8fba131ad5d46b8c 0x1c170457f537a805 0x3632cc098ca15135

-- Second reference vector.
#guard limbs 0x6814a2bc786a6d2d 0xa26b351e6c8042c5 0x54760e7fbc051c6c
         * limbs 0xd4c08880a5a4666d 0x29610ae0eed8f1e7 0xc34bd8e2fe5213e5
       == limbs 0x2ad322ebf2f9043b 0x8ac800aa67154c80 0x6d0f76651d3c4d0c

-- Inversion evaluates in both fields.
#guard ofBitVec (0x01090913877ed8ed#64) * (ofBitVec (0x01090913877ed8ed#64))⁻¹ == 1
#guard (0 : _root_.BF64)⁻¹ == 0
#guard y * y⁻¹ == 1

end Vectors

end CompPolyTests.Fields.Binary.BF64Poly
