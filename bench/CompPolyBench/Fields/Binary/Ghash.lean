/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPolyBench.Common
public import CompPoly.Fields.Binary.BF128Ghash.Arithmetic

/-!
# GHASH field benchmarks

Times multiplication and inversion in `ConcreteBF128Ghash`, the field
`GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)` in its polynomial basis, over a pool of
64 random 128-bit elements. Multiplication draws its operands pairwise from the
pool, as the binary tower groups do, and inversion draws one element.
-/

public section

open BF128Ghash

namespace CompPolyBench

/-- Checksum of a GHASH element: its full polynomial-basis value, so that results with
swapped limbs differ. -/
private def checksumBF128Ghash (x : ConcreteBF128Ghash) : Nat := x.toBitVec.toNat

/-- Timed sink of a GHASH element: its low word, without the allocating checksum. -/
private def sinkBF128Ghash (x : ConcreteBF128Ghash) : UInt64 := x.toBitVec.toNat.toUInt64

/-- Time one GHASH operation over a fixed pool of operand pairs; a unary operation ignores
the second operand. -/
@[specialize] private def runGhashGroup (groupKey title method inputShape : String)
    (op : ConcreteBF128Ghash → ConcreteBF128Ghash → ConcreteBF128Ghash)
    (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (values, gen) := (randomNatArray 64 (2 ^ 128 - 1)).run gen
  let pool := values.map fun n ↦ ofBitVec (BitVec.ofNat 128 n)
  let sample : Nat → ConcreteBF128Ghash × ConcreteBF128Ghash := fun i ↦
    (pool.getD (i % pool.size) 1, pool.getD ((i + 17) % pool.size) 1)
  let record ← runTimedSpec
    { name := "ghash-bf128", representation := "ConcreteBF128Ghash",
      method := method, field := "GF(2^128)", inputShape := inputShape,
      digestIterations := digestPeriod values.size }
    preset (fun i ↦ let (a, b) := sample i; op a b) checksumBF128Ghash
    sinkBF128Ghash
  pure ({ groupKey := groupKey, title := title, records := #[record] }, gen)

/-- Run the GHASH multiplication benchmark. -/
private def runGhashMul (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-mul" "GHASH field multiplication (GF(2^128))"
    "mul (ConcreteBF128Ghash)" "64 random 128-bit elements, pairwise"
    (· * ·) preset gen

/-- Run the GHASH inversion benchmark. -/
private def runGhashInv (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-inv" "GHASH field inversion (GF(2^128))"
    "inv (ConcreteBF128Ghash)" "64 random 128-bit elements"
    (fun a _ ↦ a⁻¹) preset gen

/-- Registry entries for the GHASH field benchmarks. -/
def ghashTasks : List BenchTask := [
  BenchTask.fromGroupRunner
    ⟨"fields-ghash-bf128-mul", "GHASH field multiplication (GF(2^128))"⟩
    runGhashMul,
  BenchTask.fromGroupRunner
    ⟨"fields-ghash-bf128-inv", "GHASH field inversion (GF(2^128))"⟩
    runGhashInv
]

end CompPolyBench
