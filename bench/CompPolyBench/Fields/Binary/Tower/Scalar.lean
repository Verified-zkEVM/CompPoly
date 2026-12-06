/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Derek Sorensen, Gregor Mitscha-Baude
-/
module

public import CompPolyBench.Fields.Arith
public import CompPoly.Fields.Binary.Tower.Fast

/-!
# Binary field operations matched with Binius

Fast 8-, 64-, and 128-bit Fan–Paar tower arithmetic, and the shared runner that
`Ghash.lean` also uses for the GHASH field. Multiplication has a 64-step
latency chain and two independent 32-step throughput chains. Inversion mixes a fixed
word by XOR before each of 64 inversions. Squaring uses 63 dependent operations,
which is not a whole Frobenius cycle in any selected field. Only the final result is observed.
Lean's refinements live in `Tower/Fast.lean`; the Rust driver validates cross-language
chain results before timing. Field words encode basis coefficients, not field numerals.
-/

public section

open ConcreteBinaryTower

namespace CompPolyBench

/-- Shared deterministic word pool. Excluding zero and one avoids trivial mul constants. -/
def binaryBenchPool (bits : Nat) (gen : StdGen) : Array Nat × StdGen :=
  let (xs, gen) := (randomNatArray fieldPoolSize (2 ^ bits - 3)).run gen
  (xs.map (· + 2), gen)

/-- Sixty-three dependent squares, unrolled seven at a time to avoid an identity block. -/
@[specialize] def binarySquareChain {F : Type} (square : F → F) (x : F) : F :=
  let rec @[specialize] go (n : Nat) (x : F) : F :=
    match n with
    | 0 => x
    | n + 1 => go n (square (square (square (square (square (square (square x)))))))
  go 9 x

/-- Run one binary field operation. The fast rows match the Rust workloads. -/
@[specialize] def runBinaryOperation {F : Type} (tag title opTag : String)
    (rep : ChainRep F) (add mul : F → F → F) (square inv : F → F)
    (preset : BenchPreset) : IO BenchGroup := do
  let constant := rep.constant
  let records ← match opTag with
    | "mul" => do
      let latency ← chainLatencyRow tag opTag "mul (latency)" "latency" 64 rep
        (fun x ↦ mul x constant) preset
      let throughput ← chainThroughputRow tag opTag "mul (throughput)" "throughput"
        32 rep mul preset .parallel2
      pure #[latency, throughput]
    | "square" => do
      let row ← runTimedSpec
        { name := s!"{tag}-square-{rep.suffix}", representation := rep.representation,
          method := "square (63 dependent steps)", field := rep.field,
          inputShape := chainShape 63, digestIterations := digestPeriod fieldPoolSize,
          workUnits := 63, digestClass := "latency" }
        preset
        (fun i ↦ binarySquareChain square (rep.pool.getD (i % fieldPoolSize) constant))
        rep.checksum (sink := rep.sink)
      pure #[row]
    | "inv" => do
      let row ← chainLatencyRow tag opTag "inv (XOR-mixed latency)" "latency" 64 rep
        (fun x ↦ inv (add x constant)) preset
      pure #[row]
    | _ => throw <| IO.userError s!"unknown binary field operation: {opTag}"
  pure { groupKey := s!"fields-{tag}-{opTag}", title := s!"{title} {opTag}", records }

/-- Machine-word operands for a scalar tower level. -/
private def wordRep (bits : Nat) (xs : Array Nat) : ChainRep UInt64 :=
  let pool := xs.map UInt64.ofNat
  { representation := "UInt64 table kernels", field := s!"GF(2^{bits}) Fan–Paar tower",
    suffix := "fast", pool, constant := pool.getD 0 2,
    checksum := UInt64.toNat, sink := u64Sink }

/-- Select a tower level outside the timed region, preserving statically known operations. -/
private def runTower (bits : Nat) (opTag : String) (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (xs, gen) := binaryBenchPool bits gen
  let tag := s!"tower-bt{bits}"
  let title := s!"GF(2^{bits}) tower"
  let group ← match bits with
    | 8 => do
      let rep := wordRep 8 xs
      let fast ← runBinaryOperation tag title opTag rep (· ^^^ ·)
        Fast.mul8T Fast.sq8T Fast.inv8T preset
      if opTag != "mul" then return (fast, gen)
      let recursive ← runBinaryOperation tag title opTag
        {rep with representation := "UInt64 recursive kernels", suffix := "recursive"} (· ^^^ ·)
        Fast.mul8 Fast.sq8 Fast.inv8 preset
      pure {fast with records := recursive.records ++ fast.records}
    | 64 => do
      let rep := wordRep 64 xs
      let fast ← runBinaryOperation tag title opTag rep (· ^^^ ·)
        Fast.mul64T Fast.sq64T Fast.inv64T preset
      if opTag == "square" then return (fast, gen)
      let recursive ← runBinaryOperation tag title opTag
        {rep with representation := "UInt64 recursive kernels", suffix := "recursive"} (· ^^^ ·)
        Fast.mul64 Fast.sq64 Fast.inv64 preset
      pure {fast with records := recursive.records ++ fast.records}
    | 128 =>
      let pool := xs.map Fast.FastBT128.ofNat
      let rep : ChainRep Fast.FastBT128 :=
        { representation := "FastBT128", field := "GF(2^128) Fan–Paar tower", suffix := "fast",
          pool, constant := pool.getD 0 (.ofNat 2), checksum := Fast.FastBT128.toNat,
          sink := fun x ↦ x.lo ^^^ x.hi }
      runBinaryOperation tag title opTag rep Fast.FastBT128.add Fast.FastBT128.mul
        Fast.FastBT128.square Fast.FastBT128.inv preset
    | _ => throw <| IO.userError s!"unsupported binary tower width: {bits}"
  pure (group, gen)

/-- Three representative tower sizes, with shared group names in fixtures and Rust. -/
def towerScalarTasks : List BenchTask :=
  [8, 64, 128].flatMap fun bits ↦
    ["mul", "square", "inv"].map fun op ↦
      BenchTask.fromGroupRunner
        ⟨s!"fields-tower-bt{bits}-{op}", s!"GF(2^{bits}) tower {op}"⟩ (runTower bits op)

end CompPolyBench
