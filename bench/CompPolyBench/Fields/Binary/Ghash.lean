/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPolyBench.Common
import CompPoly.Fields.Binary.BF128Ghash.Arithmetic
import CompPoly.Fields.Binary.BF128Ghash.Fast.Defs

/-!
# GHASH field benchmarks

Times multiplication, squaring, inversion and addition in the field
`GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)` in its polynomial basis, over a pool of
64 random 128-bit elements. One timed iteration is one pass over the pool: the operation on
each of the 64 pairs `(j, j + 17)`, with a starting offset that alternates between 0 and 1.
Squaring and inversion ignore the second operand. Every iteration of every row therefore
covers the whole pool, whatever the calibration chooses, and the row reports 64 work units
per iteration. A median includes the pass loop, the operand lookups, the result array and the
sink.

Each group has two rows on the same pool: the specification `ConcreteBF128Ghash`, and the
two-limb carrier `BF128Ghash.Fast.FastBF128Ghash`. Both checksums are the full
polynomial-basis value of every result, so the group checksum cross-checks the two
implementations. The timed sinks differ: the specification row reads the low 64 bits of a
128-bit bignum, and the fast row reads `x.lo`. The difference is about 2 ns per operation:
under 1% of a specification multiplication, squaring or inversion, and about 4% of a
specification addition.
-/

public section

open BF128Ghash BF128Ghash.Fast

namespace CompPolyBench

/-- Checksum of a GHASH element: its full polynomial-basis value, so that results with
swapped limbs differ. -/
private def checksumBF128Ghash (x : ConcreteBF128Ghash) : Nat := x.toBitVec.toNat

/-- Timed sink of a GHASH element: its low 64 bits. -/
private def sinkBF128Ghash (x : ConcreteBF128Ghash) : UInt64 := x.toBitVec.toNat.toUInt64

/-- Checksum of a two-limb GHASH element: its full polynomial-basis value, as for
`checksumBF128Ghash`. -/
private def checksumFastBF128Ghash (x : FastBF128Ghash) : Nat := x.toNat

/-- Timed sink of a two-limb GHASH element: its low 64 bits. -/
private def sinkFastBF128Ghash (x : FastBF128Ghash) : UInt64 := x.lo

/-- One pass of `op` over the pool: the results on the pairs `(j + o, j + o + 17)`, indices
modulo the pool size, for every `j` below the pool size. -/
@[inline] private def ghashPass {E : Type} (xs : Array E) (one : E) (op : E → E → E)
    (o : Nat) : Array E := Id.run do
  let n := xs.size
  let mut out := Array.emptyWithCapacity n
  for j in [0:n] do
    out := out.push (op (xs.getD ((j + o) % n) one) (xs.getD ((j + o + 17) % n) one))
  return out

/-- Time one GHASH operation in passes over a fixed pool of operand pairs, on the
specification and on the two-limb carrier; a unary operation ignores the second operand. -/
@[specialize] private def runGhashGroup (groupKey title op inputShape : String)
    (concreteOp : ConcreteBF128Ghash → ConcreteBF128Ghash → ConcreteBF128Ghash)
    (fastOp : FastBF128Ghash → FastBF128Ghash → FastBF128Ghash)
    (preset : BenchPreset) (gen : StdGen) : IO (BenchGroup × StdGen) := do
  let (values, gen) := (randomNatArray 64 (2 ^ 128 - 1)).run gen
  let concretePool := values.map fun n ↦ ofBitVec (BitVec.ofNat 128 n)
  let fastPool := values.map FastBF128Ghash.ofNat
  let digestIterations := digestPeriod 2
  let concreteRecord ← runTimedSpec
    { name := "ghash-bf128", representation := "ConcreteBF128Ghash",
      method := op ++ " (ConcreteBF128Ghash)", field := "GF(2^128)", inputShape := inputShape,
      digestIterations := digestIterations, workUnits := values.size }
    preset (fun i ↦ ghashPass concretePool 1 concreteOp (i % 2))
    (checksumArray checksumBF128Ghash) (arraySampleSink sinkBF128Ghash)
  let fastRecord ← runTimedSpec
    { name := "ghash-bf128-fast", representation := "FastBF128Ghash",
      method := op ++ " (FastBF128Ghash)", field := "GF(2^128)", inputShape := inputShape,
      digestIterations := digestIterations, workUnits := values.size }
    preset (fun i ↦ ghashPass fastPool FastBF128Ghash.one fastOp (i % 2))
    (checksumArray checksumFastBF128Ghash) (arraySampleSink sinkFastBF128Ghash)
  pure ({ groupKey := groupKey, title := title,
          records := #[concreteRecord, fastRecord] }, gen)

/-- Run the GHASH multiplication benchmark. -/
private def runGhashMul (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-mul" "GHASH field multiplication (GF(2^128))"
    "mul" "64 random 128-bit elements, pairwise, one pass per iteration"
    (· * ·) FastBF128Ghash.mul preset gen

/-- Run the GHASH inversion benchmark. -/
private def runGhashInv (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-inv" "GHASH field inversion (GF(2^128))"
    "inv" "64 random 128-bit elements, one pass per iteration"
    (fun a _ ↦ a⁻¹) (fun a _ ↦ FastBF128Ghash.inv a) preset gen

/-- Run the GHASH squaring benchmark. -/
private def runGhashSquare (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-square" "GHASH field squaring (GF(2^128))"
    "square" "64 random 128-bit elements, one pass per iteration"
    (fun a _ ↦ square a) (fun a _ ↦ FastBF128Ghash.square a) preset gen

/-- Run the GHASH addition benchmark. -/
private def runGhashAdd (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) :=
  runGhashGroup "fields-ghash-bf128-add" "GHASH field addition (GF(2^128))"
    "add" "64 random 128-bit elements, pairwise, one pass per iteration"
    (· + ·) FastBF128Ghash.add preset gen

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
