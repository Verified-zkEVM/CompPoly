/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Derek Sorensen
-/
module

public import CompPolyBench.Common
public import CompPoly.Fields.BabyBear.Ext4
public import CompPoly.Fields.KoalaBear.Ext4
public import CompPoly.Fields.KoalaBear.FastExt4
public import CompPoly.Fields.KoalaBear.Ext5
public import CompPoly.Fields.KoalaBear.FastExt5
public import CompPoly.Fields.KoalaBear.Ext6
public import CompPoly.Fields.Binary.BF64.Ext2

/-!
# Extension-field benchmarks

Times the two extension-field operations a STARK verifier spends its budget on: multiplication
and inversion. Covers the degree-4 binomial extensions plus the two general-modulus KoalaBear
extensions, `Ext5` (`X^5 + X^2 - 1`) and `Ext6` (`X^6 + X^3 + 1`). It also covers the degree-2
extension `BF64.Ext2` (`y^2 + x·y + 1` over `GF(2^64)`), with a third group for squaring.

Multiplication and inversion are in *separate* groups because the harness cross-checks that all
records within a group produce the same checksum — a group is a set of alternative
implementations of one operation, not a set of different operations.

Two comparisons are the point of this file:

* `mul` across degrees 4, 5 and 6 tracks how `Ext.mul` scales in `d`. At these degrees
  `mul_eq_mulFast` routes compilation through the `red` reduction table, so the growth should
  be roughly `O(d^3)`; before that change it was `O(d^5)`.
* `mul` against `inv` at the same degree is the measurement behind the "replace Fermat with a
  norm-based inverse" note in `docs/wiki/field-extensions.md`: above degree two, inversion is
  `x ^ (q^d - 2)`, so it should cost on the order of `d · log q` multiplications. At degree two
  (`BF64.Ext2`) compiled code multiplies by Karatsuba and inverts through the norm.
-/

public section

open CompPoly CompPoly.Extension

namespace CompPolyBench

/-- Input-shape label for the extension benchmarks at a given degree. -/
private def extShape (d : Nat) : String := s!"64 random degree-{d} elements, pairwise"

/-- Checksum for KoalaBear degree-4 extension elements. -/
def checksumKoalaBearExt4 (x : KoalaBear.Ext4) : Nat :=
  x.coeffs.toArray.foldl (fun acc z ↦ acc + z.val) 0

/-- Checksum for BabyBear degree-4 extension elements. -/
def checksumBabyBearExt4 (x : BabyBear.Ext4) : Nat :=
  x.coeffs.toArray.foldl (fun acc z ↦ acc + z.val) 0

/-- Encode the five canonical coefficients in order for the untimed validation pass. -/
private def checksumExt5Coords (coeff : Nat → Nat) : Nat :=
  (List.range 5).foldl (fun acc i ↦ acc * KoalaBear.fieldSize + coeff i) 0

/-- Checksum for KoalaBear degree-5 extension elements. -/
def checksumKoalaBearExt5 (x : KoalaBear.Ext5) : Nat :=
  checksumExt5Coords fun i ↦ (Ext.coeffNat x i).val

/-- Checksum for KoalaBear degree-6 extension elements. -/
def checksumKoalaBearExt6 (x : KoalaBear.Ext6) : Nat :=
  x.coeffs.toArray.foldl (fun acc z ↦ acc + z.val) 0

/-- Checksum for `GF(2^128)` elements: the sum of the two limbs' words. -/
def checksumBF64Ext2 (x : BF64.Ext2) : Nat :=
  x.coeffs.toArray.foldl (fun acc z ↦ acc + z.toBitVec.toNat) 0

/-- Generate uniformly random `GF(2^64)` words. -/
def bf64Array (size : Nat) : StateM StdGen (Array BF64) := do
  let values ← randomNatArray size (2 ^ 64 - 1)
  pure (values.map fun n ↦ BF64.ofBitVec (BitVec.ofNat 64 n))

/-- Operand-pool size of `extSampler`, and so the period of every body here. -/
private def extPoolSize : Nat := 64

/--
Time one extension operation over a field-specific sample, packaged as a single-record group.

`sample` maps an iteration index to an operand pair; `op` is the operation under test.
-/
private def runExtOp {E : Type} (groupKey title name method fieldName shape : String)
    (checksum : E → Nat) (sample : Nat → E × E) (op : E → E → E)
    (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let record ← runTimedSpec
    { name := name, representation := "Extension.Ext", method := method, field := fieldName,
      inputShape := shape, digestIterations := digestPeriod extPoolSize }
    preset (fun i ↦ let (a, b) := sample i; op a b) checksum
  pure ({ groupKey := groupKey, title := title, records := #[record] }, gen)

/-- Build a pairwise sampler by filling extension coordinates from the supplied values. -/
private def extSampler {F : Type*} [Ring F] {P : ExtensionParams F}
    (values : Array F) : Nat → Ext P × Ext P :=
  let elem (i : Nat) : Ext P :=
    Ext.ofFn fun j ↦ values.getD ((i * P.d + j.val) % values.size) 0
  let xs : Array (Ext P) := Array.ofFn (n := extPoolSize) fun i ↦ elem i.val
  fun i ↦ (xs.getD (i % extPoolSize) 1, xs.getD ((i + 17) % extPoolSize) 1)

/-- The fast element with the coordinates of a spec `KoalaBear.Ext4` element. -/
private def toFastExt4 (a : KoalaBear.Ext4) : KoalaBear.Fast.Ext4 :=
  ⟨KoalaBear.Fast.ofField (Ext.coeffNat a 0), KoalaBear.Fast.ofField (Ext.coeffNat a 1),
    KoalaBear.Fast.ofField (Ext.coeffNat a 2), KoalaBear.Fast.ofField (Ext.coeffNat a 3)⟩

/-- `checksumKoalaBearExt4` of the same element. -/
private def checksumFastExt4 (x : KoalaBear.Fast.Ext4) : Nat :=
  [x.c0, x.c1, x.c2, x.c3].foldl (fun acc z ↦ acc + (Montgomery.Native32.FastField.toField z).val) 0

/-- Time the spec `KoalaBear.Ext4` and the fast `KoalaBear.Fast.Ext4` on the same operands, as
one group; the harness checks that both produce the same checksum. -/
private def runKoalaBearExt4Pair (groupKey title name specMethod fastMethod : String)
    (specOp : KoalaBear.Ext4 → KoalaBear.Ext4 → KoalaBear.Ext4)
    (fastOp : KoalaBear.Fast.Ext4 → KoalaBear.Fast.Ext4 → KoalaBear.Fast.Ext4)
    (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (values, gen) := (koalaBearArray 256 false).run gen
  let sample := extSampler (P := KoalaBear.ext4Params.toExtensionParams) values
  let fastXs : Array (KoalaBear.Fast.Ext4 × KoalaBear.Fast.Ext4) :=
    Array.ofFn (n := extPoolSize) fun i ↦
      let (a, b) := sample i.val
      (toFastExt4 a, toFastExt4 b)
  let spec ← runTimedSpec
    { name := name, representation := "Extension.Ext", method := specMethod,
      field := "KoalaBear.Ext4", inputShape := extShape 4,
      digestIterations := digestPeriod extPoolSize }
    preset (fun i ↦ let (a, b) := sample i; specOp a b) checksumKoalaBearExt4
  let fast ← runTimedSpec
    { name := name ++ "-fast", representation := "KoalaBear.Fast.Ext4", method := fastMethod,
      field := "KoalaBear.Ext4", inputShape := extShape 4,
      digestIterations := digestPeriod extPoolSize }
    preset (fun i ↦ let (a, b) := fastXs[i % extPoolSize]!; fastOp a b)
    checksumFastExt4
    -- The raw Montgomery words: the default sink would convert to the spec field per iteration.
    (sink := fun x ↦ (x.c0.val ^^^ x.c1.val ^^^ x.c2.val ^^^ x.c3.val).toUInt64)
  pure ({ groupKey := groupKey, title := title, records := #[spec, fast] }, gen)

/-- Run the KoalaBear degree-4 multiplication benchmark. -/
private def runKoalaBearExt4Mul (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runKoalaBearExt4Pair "fields-extension-koalabear-ext4-mul"
    "Degree-4 extension multiplication (KoalaBear)" "extension-mul" "mul"
    "mul (one reduction per coefficient)" (· * ·) (· * ·) preset gen

/-- Run the KoalaBear degree-4 inversion benchmark. -/
private def runKoalaBearExt4Inv (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runKoalaBearExt4Pair "fields-extension-koalabear-ext4-inv"
    "Degree-4 extension inversion (KoalaBear)" "extension-inv" "inv (Fermat)" "inv (norm)"
    (fun a _ ↦ a⁻¹) (fun a _ ↦ a⁻¹) preset gen

/-- Run the BabyBear degree-4 multiplication benchmark. -/
private def runBabyBearExt4Mul (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (values, gen) := (babyBearArray 256 false).run gen
  runExtOp "fields-extension-babybear-ext4-mul"
    "Degree-4 extension multiplication (BabyBear)" "extension-mul" "mul" "BabyBear.Ext4"
    (extShape 4)
    checksumBabyBearExt4 (extSampler (P := BabyBear.ext4Params.toExtensionParams) values) (· * ·)
    preset gen

/-- Run the BabyBear degree-4 inversion benchmark. -/
private def runBabyBearExt4Inv (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (values, gen) := (babyBearArray 256 false).run gen
  runExtOp "fields-extension-babybear-ext4-inv"
    "Degree-4 extension inversion (BabyBear)" "extension-inv" "inv (Fermat)" "BabyBear.Ext4"
    (extShape 4)
    checksumBabyBearExt4 (extSampler (P := BabyBear.ext4Params.toExtensionParams) values)
      (fun a _ ↦ a⁻¹)
    preset gen

/-- The fast element with the coordinates of a spec `KoalaBear.Ext5` element. -/
private def toFastExt5 (a : KoalaBear.Ext5) : KoalaBear.Fast.Ext5 :=
  ⟨KoalaBear.Fast.ofField (Ext.coeffNat a 0), KoalaBear.Fast.ofField (Ext.coeffNat a 1),
    KoalaBear.Fast.ofField (Ext.coeffNat a 2), KoalaBear.Fast.ofField (Ext.coeffNat a 3),
    KoalaBear.Fast.ofField (Ext.coeffNat a 4)⟩

/-- Time the same quintic operands in both representations. Validation uses canonical
coefficients in order. The timed sinks only XOR the stored coefficient words. -/
private def runKoalaBearExt5Pair (groupKey title name specMethod fastMethod : String)
    (specOp : KoalaBear.Ext5 → KoalaBear.Ext5 → KoalaBear.Ext5)
    (fastOp : KoalaBear.Fast.Ext5 → KoalaBear.Fast.Ext5 → KoalaBear.Fast.Ext5)
    (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (values, gen) := (koalaBearArray 256 false).run gen
  let sample := extSampler (P := KoalaBear.ext5Params) values
  let specXs : Array (KoalaBear.Ext5 × KoalaBear.Ext5) :=
    Array.ofFn (n := extPoolSize) fun i ↦ sample i.val
  let fastXs := specXs.map fun (a, b) ↦ (toFastExt5 a, toFastExt5 b)
  let spec ← runTimedSpec
    { name := name, representation := "Extension.Ext", method := specMethod,
      field := "KoalaBear.Ext5", inputShape := extShape 5,
      digestIterations := digestPeriod extPoolSize }
    preset (fun i ↦ let (a, b) := specXs[i % extPoolSize]!; specOp a b)
    checksumKoalaBearExt5
    (sink := fun x ↦ x.coeffs.toArray.foldl (fun acc z ↦ acc ^^^ z.val.toUInt64) 0)
  let fast ← runTimedSpec
    { name := name ++ "-fast", representation := "KoalaBear.Fast.Ext5", method := fastMethod,
      field := "KoalaBear.Ext5", inputShape := extShape 5,
      digestIterations := digestPeriod extPoolSize }
    preset (fun i ↦ let (a, b) := fastXs[i % extPoolSize]!; fastOp a b)
    (fun x ↦ checksumExt5Coords fun i ↦ (x.coord i).toNat)
    (sink := fun x ↦ (x.c0.val ^^^ x.c1.val ^^^ x.c2.val ^^^ x.c3.val ^^^ x.c4.val).toUInt64)
  pure ({ groupKey := groupKey, title := title, records := #[spec, fast] }, gen)

/-- Run the KoalaBear degree-5 multiplication benchmark. -/
private def runKoalaBearExt5Mul (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runKoalaBearExt5Pair "fields-extension-koalabear-ext5-mul"
    "Degree-5 extension multiplication (KoalaBear)" "extension-mul" "mul (table reduction)"
    "mul (fused reduction)" (· * ·) (· * ·) preset gen

/-- Run the KoalaBear degree-5 inversion benchmark. -/
private def runKoalaBearExt5Inv (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runKoalaBearExt5Pair "fields-extension-koalabear-ext5-inv"
    "Degree-5 extension inversion (KoalaBear)" "extension-inv"
    "inv (Fermat, ZMod)" "inv (Fermat, Montgomery)"
    (fun a _ ↦ a⁻¹) (fun a _ ↦ a⁻¹) preset gen

/-- Run the KoalaBear degree-6 multiplication benchmark. -/
private def runKoalaBearExt6Mul (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (values, gen) := (koalaBearArray 256 false).run gen
  runExtOp "fields-extension-koalabear-ext6-mul"
    "Degree-6 extension multiplication (KoalaBear)" "extension-mul" "mul" "KoalaBear.Ext6"
    (extShape 6)
    checksumKoalaBearExt6 (extSampler (P := KoalaBear.ext6Params) values) (· * ·)
    preset gen

/-- Run the KoalaBear degree-6 inversion benchmark. -/
private def runKoalaBearExt6Inv (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (values, gen) := (koalaBearArray 256 false).run gen
  runExtOp "fields-extension-koalabear-ext6-inv"
    "Degree-6 extension inversion (KoalaBear)" "extension-inv" "inv (Fermat)" "KoalaBear.Ext6"
    (extShape 6)
    checksumKoalaBearExt6 (extSampler (P := KoalaBear.ext6Params) values) (fun a _ ↦ a⁻¹)
    preset gen

/-- Run the `GF(2^128)` (`BF64.Ext2`) multiplication benchmark. -/
private def runBF64Ext2Mul (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (values, gen) := (bf64Array 256).run gen
  runExtOp "fields-extension-bf64-ext2-mul"
    "Degree-2 extension multiplication (BF64)" "extension-mul" "mul" "BF64.Ext2"
    (extShape 2)
    checksumBF64Ext2 (extSampler (P := BF64.ext2Params) values) (· * ·)
    preset gen

/-- Run the `GF(2^128)` (`BF64.Ext2`) squaring benchmark: the product of an element with
itself. -/
private def runBF64Ext2Sq (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (values, gen) := (bf64Array 256).run gen
  runExtOp "fields-extension-bf64-ext2-sq"
    "Degree-2 extension squaring (BF64)" "extension-sq" "a * a" "BF64.Ext2"
    (extShape 2)
    checksumBF64Ext2 (extSampler (P := BF64.ext2Params) values) (fun a _ ↦ a * a)
    preset gen

/-- Run the `GF(2^128)` (`BF64.Ext2`) inversion benchmark. -/
private def runBF64Ext2Inv (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (values, gen) := (bf64Array 256).run gen
  runExtOp "fields-extension-bf64-ext2-inv"
    "Degree-2 extension inversion (BF64)" "extension-inv" "inv" "BF64.Ext2"
    (extShape 2)
    checksumBF64Ext2 (extSampler (P := BF64.ext2Params) values) (fun a _ ↦ a⁻¹)
    preset gen

/-- Registry entries for the extension benchmarks. -/
def extensionTasks : List BenchTask := [
  BenchTask.fromGroupRunner
    ⟨"fields-extension-koalabear-ext4-mul", "Degree-4 extension multiplication (KoalaBear)"⟩
    runKoalaBearExt4Mul,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-koalabear-ext4-inv", "Degree-4 extension inversion (KoalaBear)"⟩
    runKoalaBearExt4Inv,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-babybear-ext4-mul", "Degree-4 extension multiplication (BabyBear)"⟩
    runBabyBearExt4Mul,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-babybear-ext4-inv", "Degree-4 extension inversion (BabyBear)"⟩
    runBabyBearExt4Inv,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-koalabear-ext5-mul", "Degree-5 extension multiplication (KoalaBear)"⟩
    runKoalaBearExt5Mul,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-koalabear-ext5-inv", "Degree-5 extension inversion (KoalaBear)"⟩
    runKoalaBearExt5Inv,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-koalabear-ext6-mul", "Degree-6 extension multiplication (KoalaBear)"⟩
    runKoalaBearExt6Mul,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-koalabear-ext6-inv", "Degree-6 extension inversion (KoalaBear)"⟩
    runKoalaBearExt6Inv,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-bf64-ext2-mul", "Degree-2 extension multiplication (BF64)"⟩
    runBF64Ext2Mul,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-bf64-ext2-sq", "Degree-2 extension squaring (BF64)"⟩
    runBF64Ext2Sq,
  BenchTask.fromGroupRunner
    ⟨"fields-extension-bf64-ext2-inv", "Degree-2 extension inversion (BF64)"⟩
    runBF64Ext2Inv
]

end CompPolyBench
