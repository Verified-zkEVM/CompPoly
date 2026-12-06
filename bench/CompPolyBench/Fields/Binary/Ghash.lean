/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPolyBench.Common
public import CompPolyBench.Fields.Binary.Tower.Scalar
import CompPoly.Fields.Binary.BF128Ghash.Arithmetic
import CompPoly.Fields.Binary.BF128Ghash.Fast.Defs

/-!
# GHASH field benchmarks

Times multiplication, squaring, inversion and addition in the field
`GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)` in its polynomial basis.

Multiplication, squaring and inversion run the same chains through `ConcreteBF128Ghash` and
`FastBF128Ghash`. `scripts/bench-fields.py` matches the fast rows with Binius64's PCLMULQDQ
field `Ghash128b`.

Addition is timed over a pool of 64 random 128-bit elements. One timed iteration is one pass
over the pool: the sum of each of the 64 pairs `(j, j + 17)`, with a starting offset that
alternates between 0 and 1, so every iteration covers the whole pool and the row reports 64
work units per iteration. A median includes the pass loop, the operand lookups, the result
array and the sink. The group has two rows on the same pool: the field type
`ConcreteBF128Ghash`, whose compiled operations run on the two-limb kernel, and the kernel
called directly. Both checksums are the full polynomial-basis value of every result, so the
group checksum cross-checks the two. Both timed sinks read the low limb. Reading the field
element through `toBitVec` instead would build a 128-bit bignum, which costs more than an
addition.
-/

public section

open BF128Ghash BF128Ghash.Fast

namespace CompPolyBench

/-- Checksum of a GHASH element: its full polynomial-basis value, so that results with
swapped limbs differ. -/
private def checksumBF128Ghash (x : ConcreteBF128Ghash) : Nat := x.toBitVec.toNat

/-- Timed sink of a GHASH element: its low limb, read without building a bignum. -/
private def sinkBF128Ghash (x : ConcreteBF128Ghash) : UInt64 := x.toFast.lo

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

/-- Time GHASH addition in passes over a fixed pool of operand pairs, on the specification
and on the two-limb carrier. -/
private def runGhashAdd (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (values, gen) := (randomNatArray 64 (2 ^ 128 - 1)).run gen
  let concretePool := values.map fun n ↦ ofBitVec (BitVec.ofNat 128 n)
  let fastPool := values.map FastBF128Ghash.ofNat
  let digestIterations := digestPeriod 2
  let inputShape := "64 random 128-bit elements, pairwise, one pass per iteration"
  let concreteRecord ← runTimedSpec
    { name := "ghash-bf128", representation := "ConcreteBF128Ghash",
      method := "add (ConcreteBF128Ghash)", field := "GF(2^128)", inputShape := inputShape,
      digestIterations := digestIterations, workUnits := values.size }
    preset (fun i ↦ ghashPass concretePool 1 (· + ·) (i % 2))
    (checksumArray checksumBF128Ghash) (arraySampleSink sinkBF128Ghash)
  let fastRecord ← runTimedSpec
    { name := "ghash-bf128-fast", representation := "FastBF128Ghash",
      method := "add (FastBF128Ghash)", field := "GF(2^128)", inputShape := inputShape,
      digestIterations := digestIterations, workUnits := values.size }
    preset (fun i ↦ ghashPass fastPool FastBF128Ghash.one FastBF128Ghash.add (i % 2))
    (checksumArray checksumFastBF128Ghash) (arraySampleSink sinkFastBF128Ghash)
  pure ({ groupKey := "fields-ghash-bf128-add", title := "GHASH field addition (GF(2^128))",
          records := #[concreteRecord, fastRecord] }, gen)

/-- Run one GHASH operation on the chained workload matched with Binius64. -/
private def runGhashChained (opTag : String) (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (xs, gen) := binaryBenchPool 128 gen
  let pool := xs.map FastBF128Ghash.ofNat
  let rep : ChainRep FastBF128Ghash :=
    { representation := "FastBF128Ghash", field := "GF(2^128) GHASH polynomial basis",
      suffix := "fast", pool, constant := pool.getD 0 (.ofNat 2),
      checksum := FastBF128Ghash.toNat, sink := fun x ↦ x.lo ^^^ x.hi }
  let group ← runBinaryOperation "ghash-bf128" "GHASH field (GF(2^128))" opTag rep
    FastBF128Ghash.add FastBF128Ghash.mul FastBF128Ghash.square FastBF128Ghash.inv preset
  let concretePool := xs.map fun n ↦ ofBitVec (BitVec.ofNat 128 n)
  let concrete : ChainRep ConcreteBF128Ghash :=
    { representation := "ConcreteBF128Ghash", field := rep.field, suffix := "concrete",
      pool := concretePool, constant := concretePool.getD 0 (ofBitVec 2),
      checksum := checksumBF128Ghash, sink := sinkBF128Ghash }
  let reference ← runBinaryOperation "ghash-bf128" "GHASH field (GF(2^128))" opTag concrete
    (· + ·) (· * ·) BF128Ghash.square (·⁻¹) preset
  pure ({group with records := reference.records ++ group.records}, gen)

/-- Registry entries for the GHASH field benchmarks. -/
def ghashTasks : List BenchTask :=
  (["mul", "inv", "square"].map fun op ↦
    BenchTask.fromGroupRunner
      ⟨s!"fields-ghash-bf128-{op}", s!"GHASH field (GF(2^128)) {op}"⟩ (runGhashChained op)) ++
  [BenchTask.fromGroupRunner
    ⟨"fields-ghash-bf128-add", "GHASH field addition (GF(2^128))"⟩ runGhashAdd]

end CompPolyBench
