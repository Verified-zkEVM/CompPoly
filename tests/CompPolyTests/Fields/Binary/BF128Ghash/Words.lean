/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Fields.Binary.BF128Ghash.Impl
public import CompPoly.Fields.Binary.BF128Ghash.Impl

/-!
# GHASH arithmetic on the stored limbs

`ConcreteBF128Ghash` stores its coordinates as the two `UInt64` limbs of
`BF128Ghash.Fast.FastBF128Ghash`. These `#guard`s run the compiled instances, which the
`@[csimp]` lemmas route to the two-limb kernel. They check the split of the coordinates into
limbs, then products, squares, inverses and powers on operands whose top bit is set in the low
limb, in the high limb or in both. The fixed vectors come from an independent bitwise
carry-less multiplication and reduction. Pseudo-random operands are also compared with the
specification product `reduce_clMul (clMul _ _)` on bit vectors, which no `@[csimp]` lemma
replaces.
-/

public meta section

namespace CompPolyTests.GhashWords

open BF128Ghash BF128Ghash.Fast

/-- The element whose coordinate word is `x`. -/
private def e (x : Nat) : ConcreteBF128Ghash := ofBitVec (BitVec.ofNat 128 x)

/-- The coefficient of `X^63` alone: the top bit of the low limb. -/
private def loTop : ConcreteBF128Ghash := e 0x8000000000000000
/-- The coefficient of `X^127` alone: the top bit of the high limb. -/
private def hiTop : ConcreteBF128Ghash := e 0x80000000000000000000000000000000
/-- The top bits of both limbs. -/
private def both : ConcreteBF128Ghash := e 0x80000000000000008000000000000000
/-- Every coefficient set. -/
private def ones : ConcreteBF128Ghash := e (2 ^ 128 - 1)
private def a : ConcreteBF128Ghash := e 0x0123456789abcdefdeadbeefcafebabe
private def b : ConcreteBF128Ghash := e 0xfedcba9876543210123456789abcdef0
/-- The lowest and highest bit of each limb. -/
private def c : ConcreteBF128Ghash := e 0x80000000000000018000000000000001

/-! ### Storage -/

#guard a.toFast == ⟨0xdeadbeefcafebabe, 0x0123456789abcdef⟩
#guard hiTop.toFast == ⟨0, 0x8000000000000000⟩
#guard loTop.toFast == ⟨0x8000000000000000, 0⟩
#guard (ofFast ⟨0xdeadbeefcafebabe, 0x0123456789abcdef⟩).toBitVec ==
  0x0123456789abcdefdeadbeefcafebabe#128
#guard (0 : ConcreteBF128Ghash).toFast == ⟨0, 0⟩
#guard (1 : ConcreteBF128Ghash).toFast == ⟨1, 0⟩
#guard (a + b).toFast == ⟨0xdeadbeefcafebabe ^^^ 0x123456789abcdef0,
  0x0123456789abcdef ^^^ 0xfedcba9876543210⟩
#guard a + a == 0
#guard a - b == a + b
#guard a != b

/-! ### Products and squares -/

#guard loTop * loTop == e 0x40000000000000000000000000000000
#guard hiTop * hiTop == e 0xc0000000000000000000000000001067
#guard loTop * hiTop == e 0x0000000000000021c000000000000000
#guard both * both == e 0x80000000000000000000000000001067
#guard ones * ones == e 0x5555555555555555555555555555402f
#guard a * b == e 0xc017687a48cb008a37aaf190e789c934
#guard c * ones == e 0xffffffffffffffbcffffffffffffe038
#guard hiTop * a == e 0x4b2534f934dacb3027cfa7b505d23d1d
#guard hiTop * e 2 == e 0x87
#guard a * 0 == 0
#guard a * 1 == a

#guard square loTop == e 0x40000000000000000000000000000000
#guard square hiTop == e 0xc0000000000000000000000000001067
#guard square both == e 0x80000000000000000000000000001067
#guard square ones == e 0x5555555555555555555555555555402f
#guard square a == e 0x51d15ac23da9329fb120aa26dc58c27f
#guard square b == e 0x01811b8369e9738aa020ba22c848c751
#guard square c == e 0x800000000000000000000000000010e1
-- `X ^ (2 ^ 7) = X ^ 128 = X^7 + X^2 + X + 1`, and raising to `2 ^ 128` is the identity
#guard powTwoPow (e 2) 7 == e 0x87
#guard powTwoPow a 128 == a

/-! ### Inverses -/

#guard loTop⁻¹ == e 0x604395d27ef1a8b60000000000000031
#guard hiTop⁻¹ == e 0xb604395d27ef1a8b604395d27ef1a8ee
#guard both⁻¹ == e 0x9c5350ef62674463fc10c53d1c96ec98
#guard ones⁻¹ == e 0xfe08629e8e4b766afc10c53d1c96eca8
#guard a⁻¹ == e 0x589b186ec34fde689ef09806297a1353
#guard b⁻¹ == e 0x1d7236c71f3b93c28b70b17c74fec59e
#guard c⁻¹ == e 0xf430c01ec8f9612c147145008d642ef5
#guard (0 : ConcreteBF128Ghash)⁻¹ == 0
#guard (1 : ConcreteBF128Ghash)⁻¹ == 1
#guard a / a == 1
#guard invItohTsujii hiTop == e 0xb604395d27ef1a8b604395d27ef1a8ee

/-! ### Powers -/

#guard a ^ 1000 == e 0xdb30f39d0cab1db6226d0391996208c2
#guard hiTop ^ 3 == e 0xa000000000000000000000000004390e
#guard a ^ (2 ^ 128 - 1) == 1
#guard a ^ 0 == 1
#guard (0 : ConcreteBF128Ghash) ^ 0 == 1
#guard (0 : ConcreteBF128Ghash) ^ 5 == 0
#guard a ^ (-3 : ℤ) == e 0xb6733f3abc25d90d29714c57e26f90dc
#guard a ^ (-1 : ℤ) == a⁻¹
#guard a ^ (5 : ℤ) == a ^ 5

/-! ### Pseudo-random operands against the specification -/

/-- The specification product on bit vectors. No `@[csimp]` lemma replaces `reduce_clMul` or
`clMul`, so this runs the specification. -/
private def specMul (x y : ConcreteBF128Ghash) : BitVec 128 :=
  reduce_clMul (BinaryField.clMul x.toBitVec y.toBitVec)

/-- A 64-bit linear congruential step. -/
private def lcg (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- `count` pseudo-random elements, each from two consecutive steps of `lcg`. -/
private def randomElements (count : Nat) : Array ConcreteBF128Ghash := Id.run do
  let mut s : UInt64 := 0x9e3779b97f4a7c15
  let mut out := #[]
  for _ in [0:count] do
    let lo := lcg s
    let hi := lcg lo
    s := hi
    out := out.push (ofFast ⟨lo, hi⟩)
  return out

private def pool : Array ConcreteBF128Ghash := randomElements 64

#guard (List.range 64).all fun i ↦
  let x := pool[i]!
  let y := pool[(i + 17) % 64]!
  (x * y).toBitVec == specMul x y && (square x).toBitVec == specMul x x &&
    (x + y).toBitVec == (x.toBitVec ^^^ y.toBitVec)

#guard pool.all fun x ↦ x * x⁻¹ == 1 && x ^ 3 == x * x * x

end CompPolyTests.GhashWords
