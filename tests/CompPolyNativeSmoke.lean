/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CompPoly Contributors
-/
module

public import CompPoly.Fields.Binary.Aes.Ghash
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Basic
public import CompPoly.Fields.Binary.BF128Ghash.Impl
public import CompPoly.Fields.Binary.BF64.Ext3
public import CompPoly.Fields.Binary.Tower.Fast.Multilinear
public import CompPolyTests.Fields.Montgomery.InterpolateCosetPacked
public import CompPolyTests.NTT.NativeStorage
public import CompPolyTests.NTT.Packed

/-!
# Native field startup and arithmetic checks

This executable checks canonical arithmetic in AES, BF64, its cubic extension, GHASH,
the two-limb GHASH carrier, and the binary tower, including packed coefficient evaluation.
It also checks the backported `ByteArray` word accessors under the packed FFT against
independent bytewise Lean operations, and runs the packed FFT and coset interpolation over
KoalaBear and BabyBear.
The test guide documents resource limits for native initialization and execution.
Unlike compile-time guards, this target exercises the linked executable's module initializers.
The extension product uses the reference vector from the existing BF64 regression tests.
These checks provide implementation evidence; they are not kernel proofs or benchmarks.
-/

public section

namespace CompPolyTests.NativeSmoke

/-- Construct the three extension coefficients from polynomial-basis words in ascending order. -/
private def fromWords (c0 c1 c2 : BitVec 64) : BF64.Ext3 :=
  CompPoly.Extension.Ext.ofFn fun i =>
    BF64.ofBitVec (if i.val = 0 then c0 else if i.val = 1 then c1 else c2)

/-- Fail the native executable when an arithmetic result differs from its expected value. -/
private def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"Native field check failed: `{label}`")

/-- Exercise multiplication and inversion through generic field data. -/
private def inverseProduct {F : Type*} [Field F] (x : F) : F := x * x⁻¹

/-- Check large signed powers through the field dictionary at a nonzero tower element. -/
@[noinline, nospecialize]
private def checkTowerPowers {F : Type*} [Field F] [BEq F] (x : F) : IO Unit := do
  check "tower natural power" (x ^ (2 ^ 128 : ℕ) == x)
  check "tower integer power" (x ^ (-((2 ^ 128 : ℕ) : ℤ)) == x⁻¹)
  check "tower zero natural exponent" ((0 : F) ^ (0 : ℕ) == 1)
  check "tower zero integer exponent" ((0 : F) ^ (0 : ℤ) == 1)
  check "tower positive power of zero" ((0 : F) ^ (2 ^ 128 : ℕ) == 0)
  check "tower negative power of zero" ((0 : F) ^ (-((2 ^ 128 : ℕ) : ℤ)) == 0)

open CompPoly ConcreteBinaryTower.Fast

/-- Evaluate coefficients through the generic eager product-accumulation entry point. -/
private def eagerEval {F : Type*} [CommSemiring F] {n : ℕ}
    (p : CMlPolynomial F n) (x : Vector F n) : F :=
  CMlPolynomial.evalWithProducts (· * ·) (AddMonoidHom.id F) p x

/-- Check complete output words for packed accumulation and coefficient evaluation. -/
private def checkPackedAccumulation : IO Unit := do
  let words := #v[0, 1, 2, 3, 2 ^ 63, 2 ^ 64, 2 ^ 127, 2 ^ 127 + 2 ^ 64 + 7]
  for w in words do
    let init := FastBT128.ofNat w
    let a := (#v[w, w + 1, 2 ^ 64, 2 ^ 127]).map
      FastBT128.ofNat
    let b := (#v[2 ^ 127, 2 ^ 63, w, 3]).map FastBT128.ofNat
    let result := Vector.accumulateProducts (· * ·) init a b
    let reference := Vector.accumulateProducts (· * ·)
      (ConcreteBinaryTower.fromNat (k := 7) w)
      (a.map FastBT128.toConcrete)
      (b.map FastBT128.toConcrete)
    check "packed accumulation full word" (result.toNat == reference.toNat)
    check "packed empty accumulation"
      ((Vector.accumulateProducts (· * ·) init #v[] #v[]).toNat == w)
    let cancel := Vector.accumulateProducts (· * ·) init #v[init, init] #v[init, init]
    check "packed cancelling accumulation" (cancel.toNat == w)
    let point := (#v[2, w]).map FastBT128.ofNat
    let evaluated := eagerEval a point
    let evaluatedReference := CMlPolynomial.eval
      (a.map FastBT128.toConcrete)
      (point.map FastBT128.toConcrete)
    check "packed coefficient evaluation full word" (evaluated.toNat == evaluatedReference.toNat)
    check "packed constant evaluation" ((eagerEval #v[init] #v[]).toNat == w)
  let two := FastBT128.ofNat 2
  let three := FastBT128.ofNat 3
  check "packed coefficient order" ((eagerEval #v[0, 1, 0, 0] #v[two, three]).toNat == 2)
  check "packed coefficient order reversed"
    ((eagerEval #v[0, 1, 0, 0] #v[three, two]).toNat == 3)
  check "packed monomial product" ((eagerEval #v[0, 0, 0, 1] #v[two, three]).toNat == 1)
  let polynomialTwo := BF64.ofBitVec (2#64)
  let towerTwo := ConcreteBinaryTower.fromNat (k := 6) 2
  check "same-width presentation distinction"
    ((polynomialTwo * polynomialTwo).toBitVec.toNat == 4 &&
      (towerTwo * towerTwo).toNat == 3)

/-- Exercise the actual generic field dictionary without inlining or specialization. -/
@[noinline, nospecialize]
private def checkGhashOperations {F : Type*} [Field F] [BEq F]
    (x expectedInverse : F) : IO Unit := do
  check "GHASH generic inverse" (x⁻¹ == expectedInverse)
  check "GHASH generic zero inverse" ((0 : F)⁻¹ == 0)
  check "GHASH generic division" (x / x == 1)
  check "GHASH division by zero" (x / 0 == 0)
  check "GHASH zero numerator" ((0 : F) / x == 0)
  check "GHASH natural power" (x ^ (2 ^ 128 - 2 : ℕ) == expectedInverse)
  check "GHASH integer power" (x ^ (-((2 ^ 128 - 1 : ℕ) : ℤ)) == 1)
  check "GHASH zero power" ((0 : F) ^ (0 : ℕ) == 1)
  check "GHASH positive power of zero" ((0 : F) ^ (2 ^ 128 : ℕ) == 0)
  check "GHASH negative power of zero" ((0 : F) ^ (-1 : ℤ) == 0)
  check "GHASH natural cast" ((2 : F) == 0)
  check "GHASH integer cast" (((-3 : ℤ) : F) == 1)
  check "GHASH natural scalar" ((2 : ℕ) • x == 0)
  check "GHASH integer scalar" ((-3 : ℤ) • x == x)
  check "GHASH rational cast" (((3 / 5 : ℚ) : F) == 1)
  check "GHASH vanishing rational denominator" (((1 / 2 : ℚ) : F) == 0)
  check "GHASH nonnegative rational cast" (((3 / 5 : ℚ≥0) : F) == 1)
  check "GHASH vanishing nonnegative rational denominator" (((1 / 2 : ℚ≥0) : F) == 0)
  check "GHASH rational scalar" ((-3 / 5 : ℚ) • x == x)
  check "GHASH vanishing rational scalar" ((1 / 2 : ℚ) • x == 0)
  check "GHASH nonnegative rational scalar" ((3 / 5 : ℚ≥0) • x == x)
  check "GHASH vanishing nonnegative rational scalar" ((1 / 2 : ℚ≥0) • x == 0)

open BF128Ghash.Fast in
/-- Check the two-limb GHASH carrier against the specification field on words that set the
low and high limbs, the top bit and the reduction boundary. -/
private def checkFastGhash : IO Unit := do
  let words : Array Nat := #[0, 1, 2, 3, 0x87, 2 ^ 63, 2 ^ 64, 2 ^ 127, 2 ^ 128 - 1,
    0x0123456789ABCDEFDEADBEEFCAFEBABE, 0xFEDCBA9876543210123456789ABCDEF0]
  for u in words do
    let x := FastBF128Ghash.ofNat u
    check "fast GHASH word round trip" (x.toNat == u)
    check "GHASH word splits into limbs"
      (BF128Ghash.toFast (BF128Ghash.ofBitVec (BitVec.ofNat 128 u)) == x)
    check "low word of a natural number" (BinaryField.lowWord u == u.toUInt64)
    check "low word of a large natural number"
      (BinaryField.lowWord (u + 2 ^ 200) == u.toUInt64)
    check "fast GHASH inverse agrees"
      ((FastBF128Ghash.toConcrete x⁻¹) == (FastBF128Ghash.toConcrete x)⁻¹)
    check "fast GHASH square matches the product kernel"
      (FastBF128Ghash.toConcrete (FastBF128Ghash.square x) ==
        FastBF128Ghash.toConcrete x * FastBF128Ghash.toConcrete x)
    for v in words do
      let y := FastBF128Ghash.ofNat v
      check "fast GHASH product agrees"
        (FastBF128Ghash.toConcrete (x * y) ==
          FastBF128Ghash.toConcrete x * FastBF128Ghash.toConcrete y)
      check "fast GHASH sum agrees"
        (FastBF128Ghash.toConcrete (x + y) ==
          FastBF128Ghash.toConcrete x + FastBF128Ghash.toConcrete y)
  let high := FastBF128Ghash.ofNat (2 ^ 127)
  check "fast GHASH reduction" ((high * FastBF128Ghash.ofNat 2).toNat == 0x87)
  checkGhashOperations high (FastBF128Ghash.ofNat 0xb604395d27ef1a8b604395d27ef1a8ee)

/-- Check scalar operations, embeddings, tower powers, and packed coefficient accumulation. -/
def run : IO Unit := do
  check "BF64 reduction"
    (((BF64.ofBitVec (0x8000000000000000#64)) * BF64.ofBitVec (2#64)).toBitVec == 0x1b#64)
  let x := BF64.ofBitVec (0x01090913877ed8ed#64)
  check "BF64 addition" ((x + 1).toBitVec == 0x01090913877ed8ec#64)
  check "BF64 inverse" (inverseProduct x == 1)
  check "BF64 zero inverse" ((0 : BF64)⁻¹ == 0)
  let a := fromWords 0x950e87d7f5606615 0x2c61275c9e6b6cf8 0x1f00bca0042db923
  let b := fromWords 0x6dbca290a9eab706 0x4c10a4fe30cffdda 0xf26fff4cc4fd394d
  let product := fromWords 0x888a0fc35abaf5f6 0x68a84cbc132b0649 0x9fdeaf613003cabe
  check "Ext3 reference product" (a * b == product)
  check "Ext3 addition"
    (a + 1 == fromWords 0x950e87d7f5606614 0x2c61275c9e6b6cf8 0x1f00bca0042db923)
  check "Ext3 inverse" (inverseProduct a == 1)
  check "Ext3 zero inverse" ((0 : BF64.Ext3)⁻¹ == 0)
  let towerGenerator := ConcreteBinaryTower.fromNat (k := 1) 2
  check "tower power encoding" ((towerGenerator ^ (2 : ℕ)).toNat == 3)
  checkTowerPowers towerGenerator
  checkTowerPowers (F := ConcreteBinaryTower.ConcreteBTField 3)
    (ConcreteBinaryTower.fromNat 0x80)
  checkTowerPowers (F := ConcreteBinaryTower.ConcreteBTField 7)
    (ConcreteBinaryTower.fromNat 0x80000000000000000000000000000000)
  checkPackedAccumulation
  let aes := AesField.ofBitVec (0x53#8)
  check "AES reduction"
    (((AesField.ofBitVec (0x80#8)) * AesField.ofBitVec (2#8)).toBitVec == 0x1b#8)
  check "AES reference product"
    (((AesField.ofBitVec (0x57#8)) * AesField.ofBitVec (0x13#8)).toBitVec == 0xfe#8)
  check "AES inverse vector" (aes⁻¹.toBitVec == 0xca#8)
  check "AES generic inverse" (inverseProduct aes == 1)
  check "AES zero inverse" ((0 : AesField)⁻¹ == 0)
  check "AES embedding generator"
    ((AesField.toGhash (AesField.ofBitVec (2#8))).toBitVec ==
      0x0dcb364640a222fe6b8330483c2e9849#128)
  check "AES embedding product"
    (AesField.toGhash (aes * AesField.ofBitVec (0xca#8)) ==
      AesField.toGhash aes * AesField.toGhash (AesField.ofBitVec (0xca#8)))
  check "AES embedding inverse" (AesField.toGhash aes⁻¹ == (AesField.toGhash aes)⁻¹)
  check "AES embedding zero" (AesField.toGhash 0 == 0)
  let high := BF128Ghash.ofBitVec (0x80000000000000000000000000000000#128)
  let expectedInverse := BF128Ghash.ofBitVec (0x0b604395d27ef1a8b604395d27ef1a8ee#128)
  check "GHASH reduction" ((high * BF128Ghash.ofBitVec (2#128)).toBitVec == 0x87#128)
  check "GHASH named inverse" (BF128Ghash.invItohTsujii high == expectedInverse)
  checkGhashOperations high expectedInverse
  checkFastGhash
  CompPolyTests.NTT.NativeStorage.run
  CompPolyTests.NTT.Packed.run
  CompPolyTests.Fields.Montgomery.InterpolateCosetPacked.run
  IO.println "Native field startup and arithmetic checks passed."

end CompPolyTests.NativeSmoke

/-- Entry point for the bounded native smoke test. -/
def main : IO Unit := CompPolyTests.NativeSmoke.run
