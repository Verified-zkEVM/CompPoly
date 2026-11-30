/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPolyBench.Fields.Arith
public import CompPoly.Fields.Binary.BF64.Impl

/-!
# Polynomial-basis `GF(2^64)` benchmarks

Times multiplication, addition, squaring, inversion and exponentiation in
`GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`, the field `BF64`. Every group has two rows on the
same operand pool:

* `spec` computes on `BitVec 64` with the specification functions: `BF64.reduce` of the
  bit-vector carry-less product, `xor`, and Fermat inversion `a ^ (2 ^ 64 - 2)` by a binary
  ladder over that product.
* `bf64` computes on the carrier `BF64` through its instances and named operations, which is
  what callers and the generic extension code in `BF64/Ext3.lean` run.

The two rows of a group compute the same values by different code, so the group checksum
cross-checks the carrier against the specification on random inputs. Both checksums are the
full polynomial-basis value, and both sinks read the low 64 bits of that value through a
natural number.

Multiplication and addition carry a latency and a throughput row, as the prime-field groups
in `CompPolyBench.Fields.Arith` do. Squaring is a latency chain of `chainRounds` squarings.
Inversion and exponentiation are latency chains of `expChainRounds` operations, each step
adding a fixed operand first so the chain does not cycle between two values.
-/

public section

namespace CompPolyBench

open BinaryField

/-! ## The specification on bit vectors -/

/-- Specification multiplication: the reduced carry-less product of two words. -/
private def bf64SpecMul (a b : BitVec 64) : BitVec 64 :=
  BF64.reduce (carryLessMul (w := 128) a b)

/-- `acc * base ^ e` by a binary ladder of `bf64SpecMul`, reading `fuel` bits of `e`. -/
private def bf64SpecPowGo (acc base : BitVec 64) (e : Nat) : Nat → BitVec 64
  | 0 => acc
  | fuel + 1 =>
    bf64SpecPowGo (if e % 2 = 1 then bf64SpecMul acc base else acc) (bf64SpecMul base base)
      (e / 2) fuel

/-- Specification inversion: `a ^ (2 ^ 64 - 2)`, which is zero at zero. -/
private def bf64SpecInv (a : BitVec 64) : BitVec 64 := bf64SpecPowGo 1 a (2 ^ 64 - 2) 64

/-! ## Operands -/

/-- `BF64` operands, as specification words and as carrier values, from one pool. -/
private def bf64Reps (gen : StdGen) : ChainRep (BitVec 64) × ChainRep BF64 × StdGen :=
  let (values, gen) := (randomNatArray fieldPoolSize (2 ^ 64 - 1)).run gen
  let pool : Array (BitVec 64) := values.map fun n ↦ BitVec.ofNat 64 (if n = 0 then 1 else n)
  let carrierPool := pool.map BF64.ofBitVec
  ({ representation := "BitVec 64", field := "GF(2^64) specification", suffix := "spec",
     pool := pool, constant := pool.getD 0 1, checksum := fun x ↦ x.toNat,
     sink := fun x ↦ natSink x.toNat },
   { representation := "BF64", field := "BF64", suffix := "bf64",
     pool := carrierPool, constant := carrierPool.getD 0 1,
     checksum := fun x ↦ x.toBitVec.toNat, sink := fun x ↦ natSink x.toBitVec.toNat },
   gen)

/-! ## Groups -/

/-- Time `BF64` multiplication. -/
private def runBF64Mul (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (spec, carrier, gen) := bf64Reps gen
  let group ← runBinOpGroup "fields-bf64-mul" "BF64 multiplication (GF(2^64))"
    "bf64" "mul" chainRounds throughputRounds spec bf64SpecMul carrier (· * ·) preset
  pure (group, gen)

/-- Time `BF64` addition. -/
private def runBF64Add (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (spec, carrier, gen) := bf64Reps gen
  let group ← runBinOpGroup "fields-bf64-add" "BF64 addition (GF(2^64))"
    "bf64" "add" chainRounds throughputRounds spec (· ^^^ ·) carrier (· + ·) preset
  pure (group, gen)

/-- Time `BF64` squaring as a dependent chain of `chainRounds` squarings. -/
private def runBF64Square (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (spec, carrier, gen) := bf64Reps gen
  let specRecord ← chainLatencyRow "bf64" "square" "square (latency)" "" chainRounds spec
    (fun x ↦ bf64SpecMul x x) preset
  let carrierRecord ← chainLatencyRow "bf64" "square" "square (latency)" "" chainRounds carrier
    (BF64.powTwoPow · 1) preset
  pure ({ groupKey := "fields-bf64-square", title := "BF64 squaring (GF(2^64))",
          records := #[specRecord, carrierRecord] }, gen)

/-- Time `BF64` inversion: Fermat on the specification, Itoh–Tsujii on the carrier. -/
private def runBF64Inv (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (spec, carrier, gen) := bf64Reps gen
  let group ← runUnOpGroup "fields-bf64-inv" "BF64 inversion (GF(2^64))"
    "bf64" "inv" "inv (Fermat ladder)" "inv (Itoh-Tsujii chain)"
    spec (· ^^^ ·) bf64SpecInv carrier (· + ·) (·⁻¹) preset
  pure (group, gen)

/-- Time `BF64` exponentiation by `powExponent`. -/
private def runBF64Pow (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (spec, carrier, gen) := bf64Reps gen
  let group ← runUnOpGroup "fields-bf64-pow" "BF64 exponentiation (GF(2^64))"
    "bf64" "pow" "pow (binary ladder)" "pow (binary ladder)"
    spec (· ^^^ ·) (bf64SpecPowGo 1 · powExponent 32) carrier (· + ·) (· ^ powExponent) preset
  pure (group, gen)

/-- Registry entries for the `BF64` benchmarks. -/
def bf64Tasks : List BenchTask := [
  BenchTask.fromGroupRunner ⟨"fields-bf64-mul", "BF64 multiplication (GF(2^64))"⟩ runBF64Mul,
  BenchTask.fromGroupRunner ⟨"fields-bf64-add", "BF64 addition (GF(2^64))"⟩ runBF64Add,
  BenchTask.fromGroupRunner ⟨"fields-bf64-square", "BF64 squaring (GF(2^64))"⟩ runBF64Square,
  BenchTask.fromGroupRunner ⟨"fields-bf64-inv", "BF64 inversion (GF(2^64))"⟩ runBF64Inv,
  BenchTask.fromGroupRunner ⟨"fields-bf64-pow", "BF64 exponentiation (GF(2^64))"⟩ runBF64Pow
]

end CompPolyBench
