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
multiplication and reduction.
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

-- Statements the carrier provides
example (x y : FastBF128Ghash) : toConcrete (x * y) = toConcrete x * toConcrete y :=
  toConcrete_mul x y
example (x : FastBF128Ghash) : toConcrete x⁻¹ = (toConcrete x)⁻¹ := toConcrete_inv x
example : FastBF128Ghash ≃+* ConcreteBF128Ghash := ringEquiv
example : CharP FastBF128Ghash 2 := inferInstance
end CompPolyTests.GhashFastField
