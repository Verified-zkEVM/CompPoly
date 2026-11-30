/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Fields.Binary.BF128Ghash.Fast.Bytes
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Bytes

/-!
# Fast GHASH carrier: field structure

The `Field` instance on `FastBF128Ghash` is cross-checked against `ConcreteBF128Ghash`
through `toConcrete`. The fixed vectors come from an independent bitwise carry-less
multiplication and reduction. A GCM known-answer check pins the bit order end to end.
-/

public meta section

namespace CompPolyTests.GhashFastField

open BF128Ghash BF128Ghash.Fast FastBF128Ghash CompPoly

private def a : FastBF128Ghash := ⟨0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF⟩
private def b : FastBF128Ghash := ⟨0x123456789ABCDEF0, 0xFEDCBA9876543210⟩
private def top : FastBF128Ghash := ⟨0, 0x8000000000000000⟩

-- Field operations
#guard a * b = ⟨0x37aaf190e789c934, 0xc017687a48cb008a⟩
#guard a⁻¹ = ⟨0x9ef09806297a1353, 0x589b186ec34fde68⟩
#guard a * a⁻¹ = 1
#guard (0 : FastBF128Ghash)⁻¹ = 0
#guard (1 : FastBF128Ghash)⁻¹ = 1
#guard (a / b) * b = a
#guard a + a = 0
#guard a - b = a + b
#guard -a = a
#guard a ^ 2 = a * a
#guard a ^ 0 = 1
#guard a ^ (2 ^ 128 - 1) = 1
#guard a ^ (-1 : ℤ) = a⁻¹
#guard a ^ (-3 : ℤ) = (a ^ 3)⁻¹
#guard top * ofNat 2 = ofNat 0x87

-- Numerals and scalars reduce mod the characteristic
#guard (5 : FastBF128Ghash) = 1
#guard (2 : FastBF128Ghash) = 0
#guard (-3 : FastBF128Ghash) = 1
#guard ((-3 : ℤ) : FastBF128Ghash) = 1
#guard (3 : ℕ) • a = a
#guard (4 : ℤ) • a = 0

-- Agreement with the specification through `toConcrete`
#guard toConcrete (a * b) = toConcrete a * toConcrete b
#guard toConcrete (top * top) = toConcrete top * toConcrete top
#guard toConcrete a⁻¹ = (toConcrete a)⁻¹
#guard toConcrete (a ^ 1000) = toConcrete a ^ 1000
#guard (toConcrete a).toBitVec.toNat = a.toNat
#guard ofConcrete (toConcrete b) = b
#guard ringEquiv.symm (ringEquiv a) = a

/-! ### GCM known answer

NIST GCM test case 2 (zero key, zero 96-bit IV, one zero plaintext block, no additional data)
has `GHASH_H(A, C) = f38cbb1ad69223dcc3457ae5b6b0f885`. GCM reads the high bit of the first
byte of a block as the coefficient of `X^0`. This carrier reads bit 0 of its word as that
coefficient, and `reflect128` converts between the two orders. -/

/-- Reverse the 128 bits of a word below `2 ^ 128`. -/
private def reflect128 (n : Nat) : Nat :=
  (List.range 128).foldl (fun acc i ↦ if n.testBit i then acc ||| 1 <<< (127 - i) else acc) 0

/-- A GCM block, read as a big-endian 128-bit number, as a field element. -/
private def ofGcmBlock (n : Nat) : FastBF128Ghash := ofNat (reflect128 n)

/-- The hash key `H = AES_K(0^128)` for the zero key `K`. -/
private def gcmH : FastBF128Ghash := ofGcmBlock 0x66e94bd4ef8a2c3b884cfa59ca342b2e

/-- The ciphertext block `C = AES_K(inc32(J0))`. -/
private def gcmC : FastBF128Ghash := ofGcmBlock 0x0388dace60b6a392f328c2b971b2fe78

/-- The length block: `len(A) = 0` and `len(C) = 128` bits. -/
private def gcmLen : FastBF128Ghash := ofGcmBlock 0x80

/-- `GHASH_H(A, C)` with empty `A`: `((C * H) + len) * H`. -/
private def gcmGhash : FastBF128Ghash := (gcmC * gcmH + gcmLen) * gcmH

#guard reflect128 (reflect128 0x0388dace60b6a392f328c2b971b2fe78) =
  0x0388dace60b6a392f328c2b971b2fe78
#guard reflect128 gcmGhash.toNat = 0xf38cbb1ad69223dcc3457ae5b6b0f885
-- The specification field gives the same hash
#guard reflect128 ((toConcrete gcmC * toConcrete gcmH + toConcrete gcmLen) *
    toConcrete gcmH).toBitVec.toNat = 0xf38cbb1ad69223dcc3457ae5b6b0f885

-- Statements the carrier provides
example (x y : FastBF128Ghash) : toConcrete (x * y) = toConcrete x * toConcrete y :=
  toConcrete_mul x y
example (x : FastBF128Ghash) : toConcrete x⁻¹ = (toConcrete x)⁻¹ := toConcrete_inv x
example : FastBF128Ghash ≃+* ConcreteBF128Ghash := ringEquiv
example : CharP FastBF128Ghash 2 := inferInstance
end CompPolyTests.GhashFastField
