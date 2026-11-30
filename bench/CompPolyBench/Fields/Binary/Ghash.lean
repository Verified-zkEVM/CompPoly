/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPolyBench.Common
import CompPoly.Fields.Binary.BF128Ghash.Arithmetic

/-!
# GHASH field benchmarks

Times multiplication, squaring, inversion and addition in `ConcreteBF128Ghash`, the field
`GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)` in its polynomial basis, over a pool of
64 random 128-bit elements. One timed iteration is one pass over the pool: the operation on
each of the 64 pairs `(j, j + 17)`, with a starting offset that alternates between 0 and 1.
Squaring and inversion ignore the second operand. Every iteration of every row therefore
covers the whole pool, whatever the calibration chooses, and the row reports 64 work units
per iteration. A median includes the pass loop, the operand lookups, the result array and the
sink.
-/

public section

open BF128Ghash

namespace CompPolyBench

/-- Checksum of a GHASH element: its full polynomial-basis value, so that results with
swapped limbs differ. -/
private def checksumBF128Ghash (x : ConcreteBF128Ghash) : Nat := x.toBitVec.toNat

/-- Timed sink of a GHASH element: its low 64 bits. -/
private def sinkBF128Ghash (x : ConcreteBF128Ghash) : UInt64 := x.toBitVec.toNat.toUInt64

/-- One pass of `op` over the pool: the results on the pairs `(j + o, j + o + 17)`, indices
modulo the pool size, for every `j` below the pool size. -/
@[inline] private def ghashPass {E : Type} (xs : Array E) (one : E) (op : E → E → E)
    (o : Nat) : Array E := Id.run do
  let n := xs.size
  let mut out := Array.emptyWithCapacity n
  for j in [0:n] do
    out := out.push (op (xs.getD ((j + o) % n) one) (xs.getD ((j + o + 17) % n) one))
  return out

/-- Time one GHASH operation in passes over a fixed pool of operand pairs; a unary operation
ignores the second operand. -/
@[specialize] private def runGhashGroup (groupKey title op inputShape : String)
    (concreteOp : ConcreteBF128Ghash → ConcreteBF128Ghash → ConcreteBF128Ghash)
    (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (values, gen) := (randomNatArray 64 (2 ^ 128 - 1)).run gen
  let concretePool := values.map fun n ↦ ofBitVec (BitVec.ofNat 128 n)
  let digestIterations := digestPeriod 2
  let concreteRecord ← runTimedSpec
    { name := "ghash-bf128", representation := "ConcreteBF128Ghash",
      method := op ++ " (ConcreteBF128Ghash)", field := "GF(2^128)", inputShape := inputShape,
      digestIterations := digestIterations, workUnits := values.size }
    preset (fun i ↦ ghashPass concretePool 1 concreteOp (i % 2))
    (checksumArray checksumBF128Ghash) (arraySampleSink sinkBF128Ghash)
  pure ({ groupKey := groupKey, title := title, records := #[concreteRecord] }, gen)

/-- Run the GHASH multiplication benchmark. -/
private def runGhashMul (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-mul" "GHASH field multiplication (GF(2^128))"
    "mul" "64 random 128-bit elements, pairwise, one pass per iteration"
    (· * ·) preset gen

/-- Run the GHASH inversion benchmark. -/
private def runGhashInv (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-inv" "GHASH field inversion (GF(2^128))"
    "inv" "64 random 128-bit elements, one pass per iteration"
    (fun a _ ↦ a⁻¹) preset gen

/-- Run the GHASH squaring benchmark. -/
private def runGhashSquare (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-square" "GHASH field squaring (GF(2^128))"
    "square" "64 random 128-bit elements, one pass per iteration"
    (fun a _ ↦ square a) preset gen

/-- Run the GHASH addition benchmark. -/
private def runGhashAdd (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-add" "GHASH field addition (GF(2^128))"
    "add" "64 random 128-bit elements, pairwise, one pass per iteration"
    (· + ·) preset gen

/-- Registry entries for the GHASH field benchmarks. -/
def ghashTasks : List BenchTask := [
  BenchTask.fromGroupRunner
    ⟨"fields-ghash-bf128-mul", "GHASH field multiplication (GF(2^128))"⟩
    runGhashMul,
  BenchTask.fromGroupRunner
    ⟨"fields-ghash-bf128-inv", "GHASH field inversion (GF(2^128))"⟩
    runGhashInv,
  BenchTask.fromGroupRunner
    ⟨"fields-ghash-bf128-square", "GHASH field squaring (GF(2^128))"⟩
    runGhashSquare,
  BenchTask.fromGroupRunner
    ⟨"fields-ghash-bf128-add", "GHASH field addition (GF(2^128))"⟩
    runGhashAdd
]

end CompPolyBench
