/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CompPoly Contributors
-/
module

public meta import CompPoly.Fields.Binary.BF64.Ext2
public meta import CompPoly.Fields.Binary.BF64.Bytes
public meta import CompPoly.Fields.Extension.Bytes
public import CompPoly.Fields.Binary.BF64.Ext2
public import CompPoly.Fields.Binary.BF64.Bytes
public import CompPoly.Fields.Extension.Bytes

/-!
# `GF(2^128)` regression tests

Reference vectors for `BF64.Ext2 = GF(2^64)[y] / (y^2 + x·y + 1)`, the field `E` of leanVM.

A Python model of `GF(2^64)` (carry-less product reduced by `x^64 + x^4 + x^3 + x + 1`) and of
`y^2 = x·y + 1` produced the reference products, squares and inverses below. It computes each
inverse as `a^(2^128 - 2)` and checks `a · a⁻¹ = 1`. A wrong modulus or a wrong coefficient
vector in `ext2Params` compiles but fails these vectors.

All checks use `#guard`, so they run the compiled arithmetic: the extension product, the
power and the field inverse that `x⁻¹` elaborates to. At degree two these are the Karatsuba
product and the norm inverse, and the last section compares them with the generic paths.
-/

public meta section

namespace CompPolyTests.Fields.Binary.BF64Ext2

open _root_.BF64 CompPoly CompPoly.Extension

/-! ## Cardinality and finiteness -/

example : Finite Ext2 := inferInstance
example : Nat.card Ext2 = 2 ^ 128 := nat_card_ext2
example [Fintype Ext2] : Fintype.card Ext2 = 2 ^ 128 := card_ext2

example : True := by
  fail_if_success
    let _ : Fintype Ext2 := inferInstance
  trivial

/-! ## Reference vectors -/

/-- The element `c0 + c1 * y`. -/
private def limbs (c0 c1 : BitVec 64) : Ext2 := Ext.ofVector #v[ofBitVec c0, ofBitVec c1]

/-- The adjoined root `y`. -/
private def y : Ext2 := limbs 0 1

/-- The base-field element `x`, embedded. -/
private def x : Ext2 := limbs 2 0

-- The defining relation `y^2 = x·y + 1`, by product and by power.
#guard y * y == x * y + 1
#guard y ^ 2 == x * y + 1
#guard y * y == limbs 1 2

-- `y⁻¹ = y + x`, since `y · (y + x) = y^2 + x·y = 1`.
#guard y⁻¹ == limbs 2 1
#guard x⁻¹ == limbs 0x800000000000000D 0

-- First reference vector: a product, a square and an inverse.
#guard limbs 0x239eed24c2c063fe 0xf768064f958507ad * limbs 0x55113dc30e9a8df5 0x5966eb44e0c67744
  == limbs 0xcd47ec8efa8a5a59 0x9c3579161778225c
#guard limbs 0x239eed24c2c063fe 0xf768064f958507ad * limbs 0x239eed24c2c063fe 0xf768064f958507ad
  == limbs 0x7ba216ca0ea6cbf3 0x8faf35a20391e62e
#guard limbs 0x239eed24c2c063fe 0xf768064f958507ad ^ 2
  == limbs 0x7ba216ca0ea6cbf3 0x8faf35a20391e62e
#guard (limbs 0x239eed24c2c063fe 0xf768064f958507ad)⁻¹
  == limbs 0xa6f10a9db6c3f748 0x4ec770d8156b83e8

-- Second reference vector.
#guard limbs 0x4ca82984fcb042d9 0xb9c48cb01720800e * limbs 0xd6c93f01a9f18630 0xa83c546dbc4d13dc
  == limbs 0x7835286ccad168f5 0xea0c20aaaf24e33b
#guard limbs 0x4ca82984fcb042d9 0xb9c48cb01720800e ^ 2
  == limbs 0x52ef9a76fdaf27e4 0x6192eb6d0eed6e07
#guard (limbs 0x4ca82984fcb042d9 0xb9c48cb01720800e)⁻¹
  == limbs 0x85f1d6af01e64cbd 0xde2340bbcebfb92d

-- Third reference vector; its second operand has a short high limb.
#guard limbs 0xa3966023df2d5c05 0xace970fccddba416 * limbs 0x4fe2c4e12b5eadad 0x00633256e25fe71d
  == limbs 0xef8867bbd9151fdf 0x79f69430480cd154
#guard limbs 0xa3966023df2d5c05 0xace970fccddba416 ^ 2
  == limbs 0x060295134e476d02 0xf64c973f062e0267
#guard (limbs 0xa3966023df2d5c05 0xace970fccddba416)⁻¹
  == limbs 0x5069b0150d7177ae 0x3fa6b98762231d1c

-- Zero inverts to zero, and division is multiplication by the inverse.
#guard (0 : Ext2)⁻¹ == 0
#guard limbs 0xcd47ec8efa8a5a59 0x9c3579161778225c / limbs 0x55113dc30e9a8df5 0x5966eb44e0c67744
  == limbs 0x239eed24c2c063fe 0xf768064f958507ad

/-! ## Inverses of pseudo-random elements -/

/-- One step of a 64-bit linear congruential generator (Knuth's MMIX constants). -/
private def lcgStep (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- `n` pseudo-random extension elements from the seed `s`, each built from two LCG outputs. -/
private def randomElems : ℕ → UInt64 → List Ext2
  | 0, _ => []
  | n + 1, s =>
    let s1 := lcgStep s
    let s2 := lcgStep s1
    limbs s1.toBitVec s2.toBitVec :: randomElems n s2

/-- Thirty-two pseudo-random elements, plus elements with one zero limb. -/
private def samples : List Ext2 :=
  randomElems 32 0x2026113000000001 ++ [limbs 0 0xdeadbeef, limbs 0xdeadbeef 0, 1]

#guard samples.all fun a => a == 0 || a * a⁻¹ == 1
#guard samples.all fun a => a⁻¹⁻¹ == a
#guard samples.all fun a => a ^ 3 == a * a * a

/-! ## Fast paths against the generic ones

At degree two, compiled code multiplies by Karatsuba and inverts through the norm. These checks
compare both with the generic table-driven product `Ext.mulTbl` and the Fermat candidate
`Ext.inv`.
-/

#guard samples.all fun a => samples.all fun b => a * b == Ext.mulTbl a b
#guard samples.all fun a => a⁻¹ == Ext.inv a

/-! ## Bytes

An element encodes as its two limbs, `y^0` first, each as eight little-endian bytes.
-/

#guard ByteCodec.width Ext2 = 16
#guard (ByteCodec.toBytes (limbs 0x0102 0x8000000000000000)).toList
  = [2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80]
#guard (ByteCodec.ofBytes? (ByteCodec.toBytes (limbs 0xdeadbeef 0x12345678)) : Option Ext2)
  = some (limbs 0xdeadbeef 0x12345678)
#guard (ByteCodec.ofByteArray? ⟨List.replicate 15 0 |>.toArray⟩ : Option Ext2) = none

end CompPolyTests.Fields.Binary.BF64Ext2
