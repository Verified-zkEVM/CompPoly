/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
module

public import Init.Data.Random
public import CompPolyBench.Harness.Budget
public import Lean.Data.Json.Parser
public import Lean.Data.Json.Printer
public import Std.Time
public import CompPoly.Fields.KoalaBear
public import CompPoly.Fields.BabyBear
public import CompPoly.Fields.Binary.AdditiveNTT.Impl
public import CompPoly.Fields.Goldilocks
public import CompPoly.Univariate.BatchEval
public import CompPoly.Univariate.Basic

/-!
# Shared Benchmark Helpers

Common data structures, input generators, checksum utilities, and report rendering
for the compiled benchmark executable.
-/

public section

open CompPoly
open ConcreteBinaryTower

namespace CompPolyBench

/-- Fixed seed used to make benchmark inputs deterministic across runs. -/
def seed : Nat := 20260504

/-- Benchmark preset controlling warmup and measured iteration counts. -/
inductive BenchPreset where
  | small
  | medium
  | large
deriving BEq

/-- Lowercase CLI/report label for a benchmark preset. -/
def BenchPreset.name : BenchPreset → String
  | BenchPreset.small => "small"
  | BenchPreset.medium => "medium"
  | BenchPreset.large => "large"

/-- Measurement budget for the active benchmark preset.

What a preset selects. It used to select an iteration count per benchmark, from
a hand-written `large medium small` triple at each of 228 call sites; a count is
not comparable between two rows of one table, goes stale as the code it measures
gets faster, and has to be re-guessed on every machine. A wall-clock budget is
comparable, and `Harness.Budget` works the count out per row. -/
def BenchPreset.budget : BenchPreset → BenchBudget
  | BenchPreset.large => largeBudget
  | BenchPreset.medium => mediumBudget
  | BenchPreset.small => smallBudget

/-- Primality witness used for generic `ZMod` benchmarks over `KoalaBear`. -/
instance : Fact (Nat.Prime KoalaBear.fieldSize) where
  out := KoalaBear.is_prime

/-- Result row emitted by one timed benchmark case. -/
structure BenchRecord where
  /-- Registry key of the group this row belongs to.

  `runTimedSpec` does not know it — a row is built before it is placed in a
  group — so it is stamped in `flattenGroups` from `BenchGroup.groupKey`, which
  `BenchTask.fromGroupRunner` single-sources from the registry that `--list` and
  `bench/ci-groups.txt` validate against. Empty until then. -/
  groupKey : String := ""
  /-- Report title of the group this row belongs to, stamped alongside the key. -/
  groupTitle : String := ""
  /-- Which rows of the group this one must agree with on a digest.

  A group is a set of rows measured together; it is not always a set of rows
  computing the *same value*. A field's `mul` and its `add` belong in one table
  and cannot share a digest. Rows are partitioned by this label and agreement is
  required within each part, so one group can carry several comparisons. Empty
  is a class like any other, which is what every pre-existing group uses. -/
  digestClass : String := ""
  name : String
  representation : String
  method : String
  preset : String
  field : String
  inputShape : String
  warmupIterations : Nat
  checksumIterations : Nat
  measuredIterations : Nat
  totalNanos : Nat
  /-- Median per-iteration cost in nanoseconds.

  A median, not a mean; it was called `averageNanos` until the name was found to
  be describing the wrong statistic. -/
  medianNanos : Nat
  /-- Elementary operations one iteration of this body performs.

  A property of the *problem*, not of the implementation: the rows of a group
  must agree on it, or a per-unit figure would divide away the very difference
  the group exists to show. One for an ordinary row; the chain length for a
  chained operation; `(n / 2) * log n` for a transform. -/
  workUnits : Nat := 1
  checksum : Nat
  sinkDigest : UInt64
  stats : SampleStats
  samples : Array Nat

/-- A set of benchmark rows expected to produce matching checksums. -/
structure BenchGroup where
  groupKey : String
  title : String
  records : Array BenchRecord

/-- Lightweight metadata for a runnable benchmark group. -/
structure BenchGroupInfo where
  groupKey : String
  title : String

/-- Selection of benchmark groups requested by the command line. -/
inductive BenchSelection where
  | all
  | only (keys : List String)

/-- Runnable benchmark group entry used by the command-line registry. -/
structure BenchTask where
  infos : List BenchGroupInfo
  runTask : BenchPreset → BenchSelection → StdGen → IO (Array BenchGroup × StdGen)

/-- Decide whether a group key should run under a selection. -/
def BenchSelection.selects : BenchSelection → String → Bool
  | BenchSelection.all, _ => true
  | BenchSelection.only keys, key => keys.any fun selected ↦ selected == key

/-- Decide whether any key in a collection should run under a selection. -/
def BenchSelection.selectsAny (selection : BenchSelection) (keys : List String) : Bool :=
  match selection with
  | BenchSelection.all => true
  | BenchSelection.only _ => keys.any selection.selects

/-- Select runnable benchmark tasks from a registry. -/
def BenchSelection.filterTasks (selection : BenchSelection)
    (tasks : List BenchTask) : List BenchTask :=
  match selection with
  | BenchSelection.all => tasks
  | BenchSelection.only _ =>
      tasks.filter fun task ↦
        selection.selectsAny (task.infos.map fun info ↦ info.groupKey)

/-- Derive a benchmark group's input generator from its key.

Seeding per group rather than threading one generator through the run is what
makes a group's inputs independent of which other groups ran, and in what order.
Without it `--group X` and `--groups X,Y` measure different inputs, a group added
anywhere changes the inputs of every group after it, and no digest can be
compared across runs. -/
def genFor (groupKey : String) : StdGen :=
  mkStdGen (seed ^^^ (String.hash groupKey).toNat)

/-- Build one registry task from metadata and a single-group runner.

The group's key and title come from `info`, which is what `--list` and the CI
allowlist validate against, so a runner cannot drift from its registration. The
incoming generator is passed through untouched; each group draws its own. -/
def BenchTask.fromGroupRunner (info : BenchGroupInfo)
    (runGroup : BenchPreset → StdGen → IO (BenchGroup × StdGen)) : BenchTask where
  infos := [info]
  runTask := fun preset _ gen ↦ do
    let (group, _) ← runGroup preset (genFor info.groupKey)
    pure (#[{ group with groupKey := info.groupKey, title := info.title }], gen)

/-- Total measured runtime across all benchmark records in a group. -/
def totalGroupNanos (records : List BenchRecord) : Nat :=
  records.foldl (fun acc record ↦ acc + record.totalNanos) 0

/-- Human-readable time units for benchmark reports. -/
inductive TimeUnit where
  | ns
  | us
  | ms
  | s

/-- Unit label used in Markdown and CLI output. -/
def TimeUnit.label : TimeUnit → String
  | TimeUnit.ns => "ns"
  | TimeUnit.us => "us"
  | TimeUnit.ms => "ms"
  | TimeUnit.s => "s"

/-- Number of nanoseconds represented by one unit. -/
def TimeUnit.divisor : TimeUnit → Nat
  | TimeUnit.ns => 1
  | TimeUnit.us => 1000
  | TimeUnit.ms => 1000000
  | TimeUnit.s => 1000000000

/-- Select the largest readable unit that keeps the largest value at least one unit. -/
def chooseTimeUnit (values : List Nat) : TimeUnit :=
  let largest := values.foldl Nat.max 0
  if largest >= TimeUnit.s.divisor then
    TimeUnit.s
  else if largest >= TimeUnit.ms.divisor then
    TimeUnit.ms
  else if largest >= TimeUnit.us.divisor then
    TimeUnit.us
  else
    TimeUnit.ns

/-- Render a fractional part rounded to two decimal places, dropping trailing zeroes. -/
def renderCentiFraction (centi : Nat) : String :=
  if centi = 0 then
    ""
  else if centi % 10 = 0 then
    "." ++ toString (centi / 10)
  else
    "." ++ (if centi < 10 then "0" else "") ++ toString centi

/-- Render a nanosecond duration in a fixed unit, rounded to at most two decimals. -/
def formatNanosInUnit (unit : TimeUnit) (nanos : Nat) : String :=
  match unit with
  | TimeUnit.ns => toString nanos
  | _ =>
      let divisor := unit.divisor
      let scaled := (nanos * 100 + divisor / 2) / divisor
      if nanos != 0 && scaled = 0 then
        "<0.01"
      else
        toString (scaled / 100) ++ renderCentiFraction (scaled % 100)

/-- Render a nanosecond duration with an explicit fixed unit label. -/
def formatNanosWithUnit (unit : TimeUnit) (nanos : Nat) : String :=
  formatNanosInUnit unit nanos ++ " " ++ unit.label

/-- Render one nanosecond duration using the best unit for that single value. -/
def formatNanosAuto (nanos : Nat) : String :=
  let unit := chooseTimeUnit [nanos]
  formatNanosWithUnit unit nanos

/-- Render in the shared unit, falling back to a labeled per-value unit when the
shared unit would collapse the value to `<0.01`. -/
def formatNanosInUnitOrAuto (unit : TimeUnit) (nanos : Nat) : String :=
  let rendered := formatNanosInUnit unit nanos
  if rendered == "<0.01" then formatNanosAuto nanos else rendered

/-- Run selected tasks from a registry and concatenate their emitted groups. -/
def runSelectedTasks (tasks : List BenchTask) (preset : BenchPreset) (selection : BenchSelection)
    (gen : StdGen) : IO (Array BenchGroup × StdGen) := do
  let mut gen := gen
  let mut groups := #[]
  for task in selection.filterTasks tasks do
    let (taskGroups, nextGen) ← task.runTask preset selection gen
    gen := nextGen
    let validateOnly ← validateOnlyRef.get
    for group in taskGroups do
      if validateOnly then
        IO.println s!"validated {group.groupKey}"
      else
        let groupTotal := totalGroupNanos group.records.toList
        IO.println s!"finished {group.groupKey} in {formatNanosAuto groupTotal}"
      groups := groups.push group
  pure (groups, gen)

/-- Hardware metadata included in benchmark reports when available. -/
structure RunnerHardware where
  runnerOs : Option String
  runnerArch : Option String
  cpuModel : Option String
  logicalCpus : Option String
  coresPerSocket : Option String
  threadsPerCore : Option String
  sockets : Option String
  ramTotal : Option String
  rootDisk : Option String
  hypervisor : Option String

/-- Build a compact timestamp identifier for generated report filenames. -/
def makeRunId : IO String := do
  -- Lean 4.32 renamed `ZonedDateTime` → local wall time lives on `PlainDateTime`.
  let started ← Std.Time.PlainDateTime.now
  pure <| started.format "yyMMdd-HHmmss"

/-- Directory holding generated benchmark output.

A single directory rather than files dropped beside the sources, so a local run
does not accumulate reports in `bench/` and CI's artifact glob cannot pick up
anything but the run it just made. -/
def outputDir : System.FilePath := "bench" / "out"

/-- Path for the generated JSONL benchmark results. -/
def resultsPath (outDir : System.FilePath) (runId : String) : System.FilePath :=
  outDir / ("results-" ++ runId ++ ".jsonl")

/-- Path for the generated Markdown benchmark report. -/
def reportPath (outDir : System.FilePath) (runId : String) : System.FilePath :=
  outDir / ("report-" ++ runId ++ ".md")

/-- Path for the per-run provenance manifest. -/
def manifestPath (outDir : System.FilePath) (runId : String) : System.FilePath :=
  outDir / ("manifest-" ++ runId ++ ".json")

/-- Path for the Markdown report of an A/B comparison. -/
def comparePath (outDir : System.FilePath) (runId : String) : System.FilePath :=
  outDir / ("compare-" ++ runId ++ ".md")

/-- Trim command output and normalize empty output to the empty string. -/
def trimCommandOutput (s : String) : String :=
  let trimmed := s.trimAscii.toString
  if trimmed.isEmpty then "" else trimmed

/-- Run an optional host-info command, returning `none` if it fails or prints nothing. -/
def runInfoCommand (cmd : String) (args : Array String) : IO (Option String) := do
  try
    let output ← IO.Process.output { cmd := cmd, args := args }
    if output.exitCode = 0 then
      let text := trimCommandOutput output.stdout
      pure <| if text.isEmpty then none else some text
    else
      pure none
  catch _ =>
    pure none

/-- Read a string field from a JSON object. -/
def jsonObjString? (json : Lean.Json) (key : String) : Option String :=
  (json.getObjVal? key >>= Lean.Json.getStr?).toOption

/-- Extract a named field from `lscpu --json` output. -/
def lscpuJsonField (output key : String) : Option String := do
  let json ← (Lean.Json.parse output).toOption
  let fields ← (json.getObjVal? "lscpu" >>= Lean.Json.getArr?).toOption
  let rec go : List Lean.Json → Option String
    | [] => none
    | field :: fields =>
        match jsonObjString? field "field", jsonObjString? field "data" with
        | some name, some value => if name = key then some value else go fields
        | _, _ => go fields
  go fields.toList

/-- Split a command-output row on ASCII spaces and tabs. -/
def whitespaceFields (s : String) : List String :=
  (s.replace "\t" " ").splitOn " " |>.filter fun field ↦ !field.isEmpty

/-- Parse the root filesystem size from `df` output. -/
def dfRootSize (output : String) : Option String :=
  let lines := output.splitOn "\n"
  match lines with
  | _header :: row :: _ =>
      match whitespaceFields row with
      | size :: _ => some size
      | _ => none
  | _ => none

/-- Parse total memory from `/proc/meminfo` and report whole GiB. -/
def memTotalGib (output : String) : Option String :=
  let rec go : List String → Option String
    | [] => none
    | line :: lines =>
        match whitespaceFields line with
        | "MemTotal:" :: kib :: _ =>
            match kib.toNat? with
            | some kib =>
                let gib := kib / (1024 * 1024)
                some <| toString gib ++ " GiB"
            | none => go lines
        | _ => go lines
  go (output.splitOn "\n")

/-- Collect best-effort GitHub runner or local machine metadata. -/
def sysctlValue (key : String) : IO (Option String) :=
  runInfoCommand "sysctl" #["-n", key]

/-- Size column of a BSD `df -h` row.

`df --output=size` is GNU-only, so the darwin probe parses the full table and the
size is the second field rather than the first. -/
def dfRootSizeBsd (output : String) : Option String :=
  match output.splitOn "\n" with
  | _header :: row :: _ =>
      match whitespaceFields row with
      | _fs :: size :: _ => some size
      | _ => none
  | _ => none

/-- Convert a byte count reported by `sysctl` to whole gibibytes. -/
def bytesToGib (text : String) : Option String :=
  (text.trimAscii.toString.toNat?).map fun bytes ↦
    toString (bytes / (1024 * 1024 * 1024)) ++ " GiB"

/-- Collect host details on darwin, where none of the Linux probes exist. -/
def collectDarwinHardware : IO RunnerHardware := do
  let cpuModel ← sysctlValue "machdep.cpu.brand_string"
  let logicalCpus ← sysctlValue "hw.logicalcpu"
  let physicalCpus ← sysctlValue "hw.physicalcpu"
  let memBytes ← sysctlValue "hw.memsize"
  let dfRoot ← runInfoCommand "df" #["-h", "/"]
  pure {
    runnerOs := some "macOS"
    runnerArch := none
    cpuModel := cpuModel
    logicalCpus := logicalCpus
    coresPerSocket := physicalCpus
    threadsPerCore := none
    sockets := some "1"
    ramTotal := memBytes.bind bytesToGib
    rootDisk := dfRoot.bind dfRootSizeBsd
    hypervisor := none }

/-- Collect host details, preferring the Linux probes and falling back to darwin's.

The Linux path is the one CI takes; the darwin path exists so a local run reports
which machine produced a number instead of `unavailable outside GitHub Actions`. -/
def collectRunnerHardware : IO RunnerHardware := do
  let runnerOs ← IO.getEnv "RUNNER_OS"
  let runnerArch ← IO.getEnv "RUNNER_ARCH"
  let nproc ← runInfoCommand "nproc" #[]
  let lscpu ← runInfoCommand "lscpu" #["--json"]
  if lscpu.isNone && nproc.isNone then
    let darwin ← collectDarwinHardware
    if darwin.cpuModel.isSome then
      return { darwin with
        runnerOs := runnerOs.orElse fun _ ↦ darwin.runnerOs
        runnerArch := runnerArch }
  let meminfo ←
    try
      let text ← IO.FS.readFile "/proc/meminfo"
      pure (some text)
    catch _ =>
      pure none
  let dfRoot ← runInfoCommand "df" #["--output=size", "-h", "/"]
  pure {
    runnerOs := runnerOs
    runnerArch := runnerArch
    cpuModel := lscpu.bind fun output ↦ lscpuJsonField output "Model name:"
    logicalCpus := nproc.orElse fun _ ↦ lscpu.bind fun output ↦ lscpuJsonField output "CPU(s):"
    coresPerSocket := lscpu.bind fun output ↦ lscpuJsonField output "Core(s) per socket:"
    threadsPerCore := lscpu.bind fun output ↦ lscpuJsonField output "Thread(s) per core:"
    sockets := lscpu.bind fun output ↦ lscpuJsonField output "Socket(s):"
    ramTotal := meminfo.bind memTotalGib
    rootDisk := dfRoot.bind dfRootSize
    hypervisor := lscpu.bind fun output ↦ lscpuJsonField output "Hypervisor vendor:"
  }

/-- Generate one pseudo-random natural number and advance the generator. -/
def nextNat (lo hi : Nat) : StateM StdGen Nat := do
  let g ← get
  let (n, g') := randNat g lo hi
  set g'
  pure n

/-- Generate an array of pseudo-random natural numbers in the given range. -/
def randomNatArray (size : Nat) (hi : Nat) : StateM StdGen (Array Nat) := do
  let mut values := #[]
  for _ in [0:size] do
    values := values.push (← nextNat 0 hi)
  pure values

/-- Generate dense or patterned-sparse coefficients over `ZMod modulus`. -/
def zmodArrayWithStride (modulus : Nat) (size sparseStride : Nat) :
    StateM StdGen (Array (ZMod modulus)) := do
  let values ← randomNatArray size (modulus - 1)
  let mut coeffs := #[]
  for i in [0:size] do
    let value : ZMod modulus :=
      if 0 < sparseStride && i % sparseStride != 0 then
        0
      else
        (values.getD i 0 : ZMod modulus)
    coeffs := coeffs.push value
  pure coeffs

/-- Generate dense or patterned-sparse coefficients over `ZMod modulus`. -/
def zmodArray (modulus : Nat) (size : Nat) (sparse : Bool) :
    StateM StdGen (Array (ZMod modulus)) :=
  zmodArrayWithStride modulus size (if sparse then 4 else 0)

/-- Generate KoalaBear coefficients with the same shape controls as `zmodArray`. -/
def koalaBearArray (size : Nat) (sparse : Bool) : StateM StdGen (Array KoalaBear.Field) := do
  zmodArray KoalaBear.fieldSize size sparse

/-- Convert KoalaBear field inputs to the native-word KoalaBear representation. -/
def koalaBearFastArray (xs : Array KoalaBear.Field) : Array KoalaBear.Fast.Field :=
  xs.map KoalaBear.Fast.ofField

/-- Convert Goldilocks field inputs to the native-word Goldilocks representation. -/
def goldilocksFastArray (xs : Array Goldilocks.Field) : Array Goldilocks.Fast.Field :=
  xs.map Goldilocks.Fast.ofField

/-- Generate KoalaBear coefficients with a nonzero every `sparseStride` entries. -/
def koalaBearArrayWithStride (size sparseStride : Nat) :
    StateM StdGen (Array KoalaBear.Field) := do
  zmodArrayWithStride KoalaBear.fieldSize size sparseStride

/-- Generate KoalaBear vectors for multilinear benchmark inputs. -/
def koalaBearVector (size : Nat) (sparse : Bool) : StateM StdGen (Array KoalaBear.Field) :=
  koalaBearArray size sparse

/-- Generate dense KoalaBear evaluation points. -/
def koalaBearPoints (size : Nat) : StateM StdGen (Array KoalaBear.Field) :=
  koalaBearArray size false

/-- Generate BabyBear coefficients with the same shape controls as `zmodArray`. -/
def babyBearArray (size : Nat) (sparse : Bool) : StateM StdGen (Array BabyBear.Field) := do
  zmodArray BabyBear.fieldSize size sparse

/-- Convert BabyBear field inputs to the native-word BabyBear representation. -/
def babyBearFastArray (xs : Array BabyBear.Field) : Array BabyBear.Fast.Field :=
  xs.map BabyBear.Fast.ofField

/-- Generate dense BabyBear evaluation points. -/
def babyBearPoints (size : Nat) : StateM StdGen (Array BabyBear.Field) :=
  babyBearArray size false

/-- Build a canonical computable polynomial from generated coefficients. -/
def cpolyOfArray {R : Type*} [Zero R] [BEq R] [LawfulBEq R]
    (coeffs : Array R) : CPolynomial R :=
  let p : CPolynomial.Raw R := coeffs
  ⟨p.trim, CPolynomial.Raw.Trim.isCanonical_trim p⟩

/-- Build a monic divisor as a product of linear factors `X - C x`. -/
def monicDivisorFromPoints {R : Type*} [Field R] [BEq R] [LawfulBEq R]
    (xs : Array R) : CPolynomial R :=
  xs.foldl (fun acc x ↦ acc * CPolynomial.linearFactor x) (CPolynomial.C 1)

/-- Mix one benchmark output value into a stable checksum accumulator. -/
def mixChecksum (acc value : Nat) : Nat :=
  (acc * 16777619 + value + 97) % 18446744073709551557

/-- Convert a KoalaBear field element to a checksum word. -/
def checksumKoalaBear (x : KoalaBear.Field) : Nat :=
  ZMod.val x

/-- Convert a fast KoalaBear element to a checksum word. -/
def checksumKoalaBearFast (x : KoalaBear.Fast.Field) : Nat :=
  x.toNat

/-- Convert a BabyBear field element to a checksum word. -/
def checksumBabyBear (x : BabyBear.Field) : Nat :=
  ZMod.val x

/-- Convert a fast BabyBear element to a checksum word. -/
def checksumBabyBearFast (x : BabyBear.Fast.Field) : Nat :=
  x.toNat

/-- Convert a fast Goldilocks element to a checksum word.

The carrier is an `abbrev` for a `Subtype`, so dot notation would resolve to
`Subtype.toNat`; call the field's own `toNat` directly. -/
def checksumGoldilocksFast (x : Goldilocks.Fast.Field) : Nat :=
  Goldilocks.Fast.toNat x

/-- Convert a `ZMod` element to a checksum word. -/
def checksumZMod {modulus : Nat} (x : ZMod modulus) : Nat :=
  ZMod.val x

/-- Convert a concrete `BTF₃` element to a checksum word. -/
def checksumBtf3 (x : AdditiveNTT.BTF₃) : Nat :=
  ConcreteBTField.toNat x

/-- Convert a concrete binary-tower field element to a checksum word. -/
def checksumConcreteBtf {k : Nat} (x : ConcreteBTField k) : Nat :=
  ConcreteBTField.toNat x

/-- Checksum an array-like benchmark result. -/
def checksumArray (checksum : α → Nat) (xs : Array α) : Nat :=
  xs.foldl (fun acc x ↦ mixChecksum acc (checksum x)) 0

/-- Checksum a canonical univariate polynomial by its coefficient array. -/
def checksumCPolynomial [Zero α] (checksum : α → Nat) (p : CPolynomial α) : Nat :=
  checksumArray checksum p.val

/-- Checksum a raw univariate polynomial by its stored coefficient array. -/
def checksumRawPolynomial (checksum : α → Nat) (p : CPolynomial.Raw α) : Nat :=
  checksumArray checksum p

/-! ### Native sinks

`UInt64`-native digests for the timed region, for carriers whose `Nat` digest
would allocate. Pass one as `runTimed`'s `sink` argument; the untimed validation
pass keeps using the `Nat` checksum either way. -/

/-- Sink a fast Goldilocks element by its underlying word.

`Goldilocks.fieldSize` exceeds `2 ^ 63`, so the `Nat` digest allocates a bignum
on most inputs while the word itself is free. -/
@[inline] def sinkGoldilocksFast (x : Goldilocks.Fast.Field) : UInt64 :=
  Subtype.val x

/-- Sink a `ZMod` element by truncating its canonical value.

Kept explicit because it is *not* free: for a modulus above `2 ^ 63` the
canonical value is a bignum, so a `ZMod` row carries an irreducible sink cost
that its fast counterpart does not. -/
@[inline] def sinkZMod {modulus : Nat} (x : ZMod modulus) : UInt64 :=
  natSink (ZMod.val x)

/-- Ceiling on digest-pass iterations.

The digest pass re-runs the benchmark body, so leaving it equal to the measured
iteration count made correctness checking cost as much as measurement. The cap is
at or above every benchmark's operand-pool size, so the oracle still sees every
input it did before. -/
def digestIterationCap : Nat := 256

/-- Digest iterations for a body whose result cycles with period `period`.

The period is a property of the benchmark body, never of the preset or the
machine: a digest derived from an iteration count is not comparable across runs,
and once those counts come from a wall-clock budget it would differ between
machines too, which makes committed digest fixtures impossible rather than merely
awkward. Truncating to the period is not a weaker check — iterations past one full
cycle recompute a bit-identical result. -/
def digestPeriod (period : Nat) : Nat := max 1 (min digestIterationCap period)

/-- Everything about one benchmark row except its body, its digest, and its sink.

Introduced because `runTimed` took five consecutive `String` arguments across
228 call sites, where a transposed pair is a silent mislabelling rather than a
type error. The three `α`-dependent arguments stay outside: giving `BenchSpec` a
type parameter to carry `sink` would put one on every literal in the suite in
order to serve the forty rows that override it, and a group with a `ZMod` row
beside a `Fast` row has a different result type per row anyway. -/
structure BenchSpec where
  /-- Row name, unique within the suite. -/
  name : String
  /-- Representation label, such as `ZMod` or `UInt64`. -/
  representation : String
  /-- Operation label, such as `mul` or `inv (Fermat chain)`. -/
  method : String
  /-- Field or configuration label. -/
  field : String
  /-- Input-shape label, shared by every row of a group. -/
  inputShape : String
  /-- Iterations of the untimed digest pass.

  Must be the body's period in `i`, never preset-shaped: see `digestPeriod`. -/
  digestIterations : Nat
  /-- Which rows of the group this row must agree with on a digest.

  Leave empty when every row of the group computes the same value. Set it to
  separate the comparisons inside a group that carries more than one; see
  `BenchRecord.digestClass`. -/
  digestClass : String := ""
  /-- Elementary operations one iteration of the body performs.

  Left at one for a row that performs its operation once. Set it and the report
  gains a per-unit column; see `BenchRecord.workUnits` for why every row of a
  group has to agree on the value. -/
  workUnits : Nat := 1
  /-- Opt out of the `--validate-only` short circuit, for the harness
  self-check, which has to be measured even when nothing else is. -/
  forceTiming : Bool := false
deriving Inhabited

/--
Time one benchmark closure and package its metadata and checksum.

The strong `Nat` digest runs *before* timing, over `spec.digestIterations` — the
period of the body in its iteration index — and is what the group agreement
check compares. `validateResult` can reject a result before it contributes to the digest.

Inside the timed region each result is folded through `sink` instead, which
defaults to truncating the `Nat` digest and should be overridden with a
`UInt64`-native digest wherever the benchmark is cheap enough for the digest to
show up in the measurement.

The row is then sized from `preset.budget`: a calibration ramp doubles as warmup
and estimates the per-iteration cost, and that estimate decides how many
iterations one sample holds and how many samples are affordable. Nothing about
the shape of the work is chosen here — an expensive row still reports `n=1`, but
now only when one iteration genuinely exhausts the budget.

Under `--validate-only` neither calibration nor sampling runs and the record
carries digests alone. Skipping calibration is the point: a ramp on a
thirteen-second body costs thirteen seconds, and `--validate-only` is the only
benchmark step on the blocking CI path. `forceTiming` opts out of the short
circuit, for the harness self-check, whose canary has nothing to compare
against a floor that was never measured.
-/
@[specialize] def runTimedSpec (spec : BenchSpec) (preset : BenchPreset)
    (run : Nat → α) (checksum : α → Nat)
    (sink : α → UInt64 := fun x ↦ natSink (checksum x))
    (validateResult : α → IO Unit := fun _ ↦ pure ()) : IO BenchRecord := do
  let body : Nat → UInt64 → UInt64 := fun i acc ↦ sinkStep acc (sink (run i))
  let mut validationChecksum := 0
  for i in [0:spec.digestIterations] do
    let result := run i
    validateResult result
    validationChecksum := mixChecksum validationChecksum (checksum result)
  let validateOnly := (← validateOnlyRef.get) && !spec.forceTiming
  let budget := preset.budget
  -- The ramp is not discounted for the digest pass the way a fixed warmup count
  -- used to be. It cannot be: the budget is in nanoseconds and the digest pass is
  -- untimed. Nor is it worth it — for a cheap body the digest is at most 256
  -- iterations against tens of milliseconds of ramp, and for an expensive one the
  -- ramp stops after its first step either way.
  let calibration ← if validateOnly then pure default else
    calibrate budget.warmupNanos body
  let plan := if validateOnly then { itersPerSample := 0, sampleCount := 0 } else
    planFromCalibration budget calibration.picosPerIteration
  let sampled ← collectSamples calibration.sink plan body
  pure {
    name := spec.name
    representation := spec.representation
    method := spec.method
    preset := preset.name
    field := spec.field
    inputShape := spec.inputShape
    warmupIterations := calibration.iterations
    checksumIterations := spec.digestIterations
    measuredIterations := sampled.totalIterations
    totalNanos := sampled.totalNanos
    medianNanos := sampled.stats.medianPicos / 1000
    workUnits := spec.workUnits
    digestClass := spec.digestClass
    checksum := validationChecksum
    sinkDigest := sampled.sink
    stats := sampled.stats
    samples := sampled.samples
  }

/-- Append benchmark records from `ys` onto `xs`. -/
def appendRecords (xs ys : Array BenchRecord) : Array BenchRecord :=
  ys.foldl (init := xs) fun acc record ↦ acc.push record

/-- Append benchmark groups from `ys` onto `xs`. -/
def appendGroups (xs ys : Array BenchGroup) : Array BenchGroup :=
  ys.foldl (init := xs) fun acc group ↦ acc.push group

/-- Flatten grouped benchmark records for JSONL output, stamping group identity.

The key and the title live only in the Markdown report otherwise, so a JSONL
consumer has to reconstruct the grouping from row names. Stamped here rather
than at `runTimedSpec`, which genuinely does not know which group a row will
end up in. -/
def flattenGroups (groups : Array BenchGroup) : Array BenchRecord :=
  groups.foldl (init := #[]) fun acc group ↦
    appendRecords acc (group.records.map fun record ↦
      { record with groupKey := group.groupKey, groupTitle := group.title })

/-! ### Run manifest

What produced a number, recorded beside it. Budget-driven sizing costs the suite
its one previously-stable provenance signal: `measured_iterations` used to be a
written-down constant, and is now a function of how fast the machine was when
the row was calibrated. Nothing else in the JSONL says which commit, which
toolchain, or which hardware a run came from.

Deliberately a separate file rather than a header line in the JSONL: every
consumer of that file assumes uniform records, and a header would break all of
them at once.
-/

/-- Provenance for one benchmark run. -/
structure RunManifest where
  /-- Timestamp identifier shared with the results and report filenames. -/
  runId : String
  /-- `git rev-parse HEAD`, or `none` outside a checkout. -/
  commit : Option String
  /-- Whether the working tree had uncommitted changes.

  Not optional in spirit: a timing taken from a dirty tree is not attributable
  to anything, and the flag is the only way a reader finds that out later. -/
  dirty : Bool
  /-- Contents of `lean-toolchain`. -/
  toolchain : Option String
  /-- Preset name, and the budget it resolved to. -/
  preset : BenchPreset
  /-- Whether this run collected timings at all. -/
  validateOnly : Bool
  /-- Group keys requested, or `none` for the whole suite. -/
  selection : Option (List String)
  /-- Groups and rows actually produced. -/
  groupCount : Nat
  /-- Rows actually produced. -/
  recordCount : Nat
  /-- Host details, as the Markdown report collects them. -/
  hardware : RunnerHardware

/-- Collect the commit and dirty flag, tolerating a non-checkout. -/
def collectGitProvenance : IO (Option String × Bool) := do
  let commit ← runInfoCommand "git" #["rev-parse", "HEAD"]
  let status ← runInfoCommand "git" #["status", "--porcelain"]
  -- `runInfoCommand` maps empty output to `none`, so a clean tree reads as
  -- `none` and any modification at all reads as `some`.
  pure (commit, status.isSome)

/-- Read the pinned toolchain, tolerating its absence. -/
def collectToolchain : IO (Option String) := do
  try
    let text ← IO.FS.readFile "lean-toolchain"
    let trimmed := trimCommandOutput text
    pure <| if trimmed.isEmpty then none else some trimmed
  catch _ =>
    pure none

/-- Gather everything the manifest records about this run. -/
def collectRunManifest (runId : String) (preset : BenchPreset) (validateOnly : Bool)
    (selection : BenchSelection) (groupCount recordCount : Nat) : IO RunManifest := do
  let (commit, dirty) ← collectGitProvenance
  let toolchain ← collectToolchain
  let hardware ← collectRunnerHardware
  pure {
    runId := runId
    commit := commit
    dirty := dirty
    toolchain := toolchain
    preset := preset
    validateOnly := validateOnly
    selection := match selection with
      | BenchSelection.all => none
      | BenchSelection.only keys => some keys
    groupCount := groupCount
    recordCount := recordCount
    hardware := hardware }

/-- Render a manifest as pretty-printed JSON. -/
def RunManifest.render (manifest : RunManifest) : String :=
  let str (value : Option String) : Lean.Json :=
    match value with
    | some text => Lean.Json.str text
    | none => Lean.Json.null
  let budget := manifest.preset.budget
  let json := Lean.Json.mkObj [
    ("run_id", Lean.Json.str manifest.runId),
    ("commit", str manifest.commit),
    ("dirty", Lean.Json.bool manifest.dirty),
    ("toolchain", str manifest.toolchain),
    ("preset", Lean.Json.str manifest.preset.name),
    ("validate_only", Lean.Json.bool manifest.validateOnly),
    ("seed", Lean.Json.num seed),
    ("budget", Lean.Json.mkObj [
      ("warmup_nanos", Lean.Json.num budget.warmupNanos),
      ("sample_nanos", Lean.Json.num budget.sampleNanos),
      ("sample_count", Lean.Json.num budget.sampleCount),
      ("measure_nanos", Lean.Json.num budget.measureNanos)]),
    ("selection", match manifest.selection with
      | none => Lean.Json.null
      | some keys => Lean.Json.arr (keys.map Lean.Json.str).toArray),
    ("group_count", Lean.Json.num manifest.groupCount),
    ("record_count", Lean.Json.num manifest.recordCount),
    ("hardware", Lean.Json.mkObj [
      ("runner_os", str manifest.hardware.runnerOs),
      ("runner_arch", str manifest.hardware.runnerArch),
      ("cpu_model", str manifest.hardware.cpuModel),
      ("logical_cpus", str manifest.hardware.logicalCpus),
      ("cores_per_socket", str manifest.hardware.coresPerSocket),
      ("threads_per_core", str manifest.hardware.threadsPerCore),
      ("sockets", str manifest.hardware.sockets),
      ("ram_total", str manifest.hardware.ramTotal),
      ("root_disk", str manifest.hardware.rootDisk),
      ("hypervisor", str manifest.hardware.hypervisor)])]
  json.pretty ++ "\n"

/-- Render a benchmark string field as a JSON string, escaped. -/
def jsonString (s : String) : String :=
  Lean.Json.renderString s

/-! ### JSONL key names

Single-sourced so that the writer below and the reader in
`CompPolyBench.Compare.Read` cannot drift apart: a renamed key changes both, and
the round-trip guards in the reader catch a key that was renamed in only one. -/

namespace JsonKey

def groupKey : String := "group_key"
def groupTitle : String := "group_title"
def name : String := "name"
def representation : String := "representation"
def method : String := "method"
def preset : String := "preset"
def field : String := "field"
def inputShape : String := "input_shape"
def warmupIterations : String := "warmup_iterations"
def checksumIterations : String := "checksum_iterations"
def measuredIterations : String := "measured_iterations"
def totalNanos : String := "total_nanos"
def medianNanos : String := "median_nanos"
def workUnits : String := "work_units"
def digestClass : String := "digest_class"
def checksum : String := "checksum"
def sinkDigest : String := "sink_digest"
def sampleCount : String := "sample_count"
def itersPerSample : String := "iters_per_sample"
def unreplicated : String := "unreplicated"
def minPicos : String := "min_picos"
def medianPicos : String := "median_picos"
def meanPicos : String := "mean_picos"
def p95Picos : String := "p95_picos"
def stddevPicos : String := "stddev_picos"
def madPicos : String := "mad_picos"
def mildOutliers : String := "mild_outliers"
def severeOutliers : String := "severe_outliers"
def samplesPicos : String := "samples_picos"

end JsonKey

/-- Render one `"key":value` member of a JSON object; `value` is already JSON. -/
def jsonField (key value : String) : String :=
  jsonString key ++ ":" ++ value

/-- Render one benchmark record as a JSONL row. -/
def BenchRecord.toJsonLine (record : BenchRecord) : String :=
  "{" ++ String.intercalate "," [
    jsonField JsonKey.groupKey (jsonString record.groupKey),
    jsonField JsonKey.groupTitle (jsonString record.groupTitle),
    jsonField JsonKey.name (jsonString record.name),
    jsonField JsonKey.representation (jsonString record.representation),
    jsonField JsonKey.method (jsonString record.method),
    jsonField JsonKey.preset (jsonString record.preset),
    jsonField JsonKey.field (jsonString record.field),
    jsonField JsonKey.inputShape (jsonString record.inputShape),
    jsonField JsonKey.warmupIterations (toString record.warmupIterations),
    jsonField JsonKey.checksumIterations (toString record.checksumIterations),
    jsonField JsonKey.measuredIterations (toString record.measuredIterations),
    jsonField JsonKey.totalNanos (toString record.totalNanos),
    jsonField JsonKey.medianNanos (toString record.medianNanos),
    jsonField JsonKey.workUnits (toString record.workUnits),
    jsonField JsonKey.digestClass (jsonString record.digestClass),
    jsonField JsonKey.checksum (toString record.checksum),
    jsonField JsonKey.sinkDigest (toString record.sinkDigest),
    jsonField JsonKey.sampleCount (toString record.stats.count),
    jsonField JsonKey.itersPerSample (toString record.stats.itersPerSample),
    jsonField JsonKey.unreplicated (if record.stats.unreplicated then "true" else "false"),
    jsonField JsonKey.minPicos (toString record.stats.minPicos),
    jsonField JsonKey.medianPicos (toString record.stats.medianPicos),
    jsonField JsonKey.meanPicos (toString record.stats.meanPicos),
    jsonField JsonKey.p95Picos (toString record.stats.p95Picos),
    jsonField JsonKey.stddevPicos (toString record.stats.stddevPicos),
    jsonField JsonKey.madPicos (toString record.stats.madPicos),
    jsonField JsonKey.mildOutliers (toString record.stats.mildOutliers),
    jsonField JsonKey.severeOutliers (toString record.stats.severeOutliers),
    jsonField JsonKey.samplesPicos
      ("[" ++ String.intercalate "," (record.samples.toList.map toString) ++ "]")
  ] ++ "}"

/-- Render all benchmark records as JSONL. -/
def renderJsonl (records : Array BenchRecord) : String :=
  String.intercalate "\n" (records.toList.map BenchRecord.toJsonLine) ++ "\n"

/-- Produce a string of spaces for Markdown table padding. -/
def spaces (n : Nat) : String :=
  String.ofList (List.replicate n ' ')

/-- Produce a string of dashes for Markdown table separators. -/
def dashes (n : Nat) : String :=
  String.ofList (List.replicate n '-')

/-- Right-pad a string to a target display width. -/
def padRight (s : String) (width : Nat) : String :=
  s ++ spaces (width - s.length)

/-- Left-pad a string to a target display width. -/
def padLeft (s : String) (width : Nat) : String :=
  spaces (width - s.length) ++ s

/-- Drop missing optional entries while preserving present ones. -/
def keepSome {α : Type*} : List (Option α) → List α
  | [] => []
  | some value :: values => value :: keepSome values
  | none :: values => keepSome values

/-- Compute the Markdown width required for a table column. -/
def columnWidth {ρ : Type} (rows : List ρ) (column : String × Bool × (ρ → String)) : Nat :=
  rows.foldl (fun width row ↦ max width (column.2.2 row).length) column.1.length

/-- Pad one Markdown table cell according to its alignment. -/
def formatCell (alignRight : Bool) (width : Nat) (s : String) : String :=
  if alignRight then padLeft s width else padRight s width

/-- Pad a list of Markdown table cells. -/
def formatCells : List String → List Nat → List Bool → List String
  | cell :: cells, width :: widths, alignRight :: alignRights =>
      formatCell alignRight width cell :: formatCells cells widths alignRights
  | _, _, _ => []

/-- Render one Markdown table row. -/
def markdownRow (cells : List String) (widths : List Nat)
    (alignRights : List Bool) : String :=
  "| " ++ String.intercalate " | " (formatCells cells widths alignRights) ++ " |"

/-- Render one Markdown table separator cell. -/
def markdownSeparatorCell (alignRight : Bool) (width : Nat) : String :=
  if alignRight then dashes ((max width 4) - 1) ++ ":" else dashes (max width 3)

/-- Render a Markdown table; each column is a header, a right-align flag, and a cell. -/
def renderMarkdownTable {ρ : Type} (columns : List (String × Bool × (ρ → String)))
    (records : List ρ) : List String :=
  let widths := columns.map (columnWidth records)
  let headers := columns.map (fun column ↦ column.1)
  let alignRights := columns.map (fun column ↦ column.2.1)
  let separator := columns.mapIdx
    (fun i column ↦ markdownSeparatorCell column.2.1 (widths.getD i 3))
  let rows := records.map fun record ↦
    markdownRow (columns.map (fun column ↦ column.2.2 record)) widths alignRights
  markdownRow headers widths (columns.map (fun _ ↦ false)) :: markdownRow separator widths
    (columns.map (fun _ ↦ false)) :: rows

/-- Return the shared checksum for a list of rows if all of them agree. -/
def matchingChecksum? (records : List BenchRecord) : Option Nat :=
  match records with
  | [] => none
  | record :: records =>
      if records.all (fun other ↦
          other.checksumIterations == record.checksumIterations &&
            other.checksum == record.checksum) then
        some record.checksum
      else
        none

/-- The digest classes present in a group, in first-appearance order. -/
def digestClasses (records : List BenchRecord) : List String :=
  records.foldl (init := []) fun seen record ↦
    if seen.contains record.digestClass then seen else seen ++ [record.digestClass]

/-- The rows of one digest class. -/
def recordsInClass (records : List BenchRecord) (cls : String) : List BenchRecord :=
  records.filter fun record ↦ record.digestClass == cls

/-- Whether every digest class in a group agrees internally.

Agreement is required *within* a class, not across the group: a group carrying a
field's `mul` and its `add` has two classes and two digests, and demanding one
digest for both would be demanding that multiplication equal addition. -/
def classesAgree (records : List BenchRecord) : Bool :=
  (digestClasses records).all fun cls ↦ (matchingChecksum? (recordsInClass records cls)).isSome

/-- Return a shared string field for a group if all rows agree. -/
def matchingString? (records : List BenchRecord) (field : BenchRecord → String) : Option String :=
  match records with
  | [] => none
  | record :: records =>
      let value := field record
      if records.all (fun other ↦ field other == value) then
        some value
      else
        none

/-- Return a shared natural-number field for a group if all rows agree. -/
def matchingNat? (records : List BenchRecord) (field : BenchRecord → Nat) : Option Nat :=
  match records with
  | [] => none
  | record :: records =>
      let value := field record
      if records.all (fun other ↦ field other == value) then
        some value
      else
        none

/-- Render a shared string metadata line for a benchmark group. -/
def renderSharedStringLine (label : String) (records : List BenchRecord)
    (field : BenchRecord → String) : Option String :=
  (matchingString? records field).map fun value ↦ "- " ++ label ++ ": `" ++ value ++ "`"

/-- Render a shared natural-number metadata line for a benchmark group. -/
def renderSharedNatLine (label : String) (records : List BenchRecord)
    (field : BenchRecord → Nat) : Option String :=
  (matchingNat? records field).map fun value ↦ "- " ++ label ++ ": `" ++ toString value ++ "`"

/-- Render a short checksum status line for a benchmark group.

One digest when the group has a single class, and one per class when it has
several, so a multi-comparison group still shows what agreed with what. -/
def renderChecksumStatus (records : List BenchRecord) : String :=
  let render (cls : String) : String :=
    let label := if cls.isEmpty then "" else cls ++ ": "
    match matchingChecksum? (recordsInClass records cls) with
    | some checksum => label ++ "`" ++ toString checksum ++ "`"
    | none => label ++ "**ERROR: mismatch detected**"
  "- Checksum: " ++ String.intercalate ", " ((digestClasses records).map render)

/-- Return benchmark groups in which some digest class does not agree. -/
def checksumMismatchGroups (groups : Array BenchGroup) : List BenchGroup :=
  groups.toList.filter fun group ↦ !classesAgree group.records.toList

/-- Return benchmark groups whose rows disagree on `workUnits`.

Rows of one group measure the same problem at the same shape, so a disagreement
here is a mis-specified group rather than something to render around: the
per-unit column would otherwise divide each row by a different denominator and
silently flatten the ratio the group exists to report. -/
def workUnitsMismatchGroups (groups : Array BenchGroup) : List BenchGroup :=
  groups.toList.filter fun group ↦
    (matchingNat? group.records.toList (fun record ↦ record.workUnits)).isNone

/-- Lookup a rendered implementation label by exact benchmark metadata. -/
def lookupImplementationLabel? : String → List (String × String) → Option String
  | _, [] => none
  | key, (source, label) :: labels =>
      if key == source then some label else lookupImplementationLabel? key labels

/-- Human-readable implementation labels keyed by benchmark record name. -/
def implementationNameLabels : List (String × String) := [
  ("univariate-mul-naive", "Naive"),
  ("univariate-mul-ntt", "NTT"),
  ("univariate-mul-ntt-fast", "Fast NTT"),
  ("univariate-mul-ntt-fast-plan", "Fast NTT with cached plan"),
  ("univariate-mul-naive-fast", "Naive"),
  ("univariate-mul-ntt-koalabear-fast", "NTT"),
  ("univariate-mul-ntt-fast-koalabear-fast", "Fast NTT"),
  ("univariate-mul-ntt-fast-plan-fast", "Fast NTT with cached plan"),
  ("univariate-mul-naive-koalabear", "Naive"),
  ("univariate-mul-ntt-koalabear", "NTT"),
  ("univariate-mul-ntt-fast-koalabear", "Fast NTT"),
  ("univariate-mul-ntt-fast-plan-koalabear", "Fast NTT with cached plan"),
  ("univariate-mul-ntt-babybear-fast", "NTT"),
  ("univariate-mul-ntt-fast-babybear-fast", "Fast NTT"),
  ("additive-ntt-btf3", "Reference implementation"),
  ("additive-ntt-btf3-fast", "Fast implementation"),
  ("additive-ntt-btf3-l4-r2", "Reference implementation"),
  ("additive-ntt-btf3-l4-r2-fast", "Fast implementation"),
  ("additive-ntt-btf4-l7-r2-fast", "Fast implementation")
]

/-- Human-readable implementation labels keyed by benchmark method. -/
def implementationMethodLabels : List (String × String) := [
  ("eval sum-of-powers", "Sum of powers"),
  ("evalHorner", "Horner"),
  ("eval", "Direct evaluation"),
  ("evalMle", "Multilinear extension"),
  ("evalManyMle", "Iterated direct evaluation"),
  ("evalManyMleByLayers", "Evaluation by layers"),
  ("evalManyHorner", "Horner"),
  ("evalManySharedPowers", "Shared powers"),
  ("evalEval", "Direct evaluation"),
  ("evalEvalHornerYThenX", "Horner in Y, then in X"),
  ("evalEvalHornerXThenY", "Horner in X, then in Y"),
  ("evalBatch", "Batch sum of powers"),
  ("evalBatchHorner", "Batch Horner"),
  ("evalBatchSubproduct naive mul/mod", "Subproduct tree, naive mul/mod"),
  ("evalBatchSubproduct naive mul/remainder-only mod",
    "Subproduct tree, naive mul/remainder-only"),
  ("evalBatchSubproduct ntt mul/remainder-only mod",
    "Subproduct tree, NTT mul/remainder-only"),
  ("evalBatchSubproduct ntt-fast mul/remainder-only mod",
    "Subproduct tree, fast NTT mul/remainder-only"),
  ("evalBatchSubproduct naive mul/reversal-convolution-low mod",
    "Subproduct tree, naive mul/reversal convolution"),
  ("evalBatchSubproduct ntt mul/reversal-ntt-low mod",
    "Subproduct tree, NTT mul/reversal low product"),
  ("evalBatchSubproduct ntt-fast mul/reversal-ntt-fast-low mod",
    "Subproduct tree, fast NTT mul/reversal low product"),
  ("smooth cyclic, canonical", "Smooth subgroup"),
  ("smooth cyclic, NTT", "Smooth subgroup, NTT"),
  ("smooth cyclic, NTTFast", "Smooth subgroup, fast NTT"),
  ("mul", "Naive"),
  ("modByMonic", "Long division"),
  ("modByMonicRemainderOnly", "Remainder-only division"),
  ("modByMonicByReversal, MulLowContext.convolution",
    "Reversal with convolution low product"),
  ("modByMonicByReversal, FastMulLow.withFallback",
    "Reversal with NTT low product"),
  ("modByMonicByReversal, NTTFast.FastMulLow.withFallback",
    "Reversal with fast NTT low product"),
  ("MulLowContext.naive", "Naive"),
  ("MulLowContext.convolution", "Convolution"),
  ("FastMulLow.withFallback", "NTT with fallback"),
  ("NTTFast.FastMulLow.withFallback", "Fast NTT with fallback"),
  ("Dense linear", "Dense linear"),
  ("Interpolation system construction", "System construction"),
  ("Homogeneous interpolation solve", "Dense solve"),
  ("Homogeneous interpolation solve, copying", "Dense solve (copying)"),
  ("Homogeneous interpolation solve, in-place", "Dense solve (in-place)"),
  ("Roth-Ruckenstein root finding with nonlinear field-root equations",
    "Roth-Ruckenstein"),
  ("Roth-Ruckenstein root finding with NTTFast field-root equations",
    "Roth-Ruckenstein, fast field roots"),
  ("Alekhnovich root finding with nonlinear field-root equations",
    "Alekhnovich"),
  ("Alekhnovich root finding with NTTFast field-root equations",
    "Alekhnovich, fast field roots"),
  ("Dense linear + RR roots", "Dense linear + RR roots"),
  ("Dense linear + Alekhnovich roots", "Dense linear + Alekhnovich roots"),
  ("Dense linear + RR roots + filter", "Dense linear + RR roots + filter"),
  ("Dense linear + Alekhnovich roots + filter",
    "Dense linear + Alekhnovich roots + filter"),
  ("Packed distance filtering", "Packed distance filtering"),
  ("computableAdditiveNTT", "Reference implementation"),
  ("computableAdditiveNTTFast", "Fast implementation")
]

/-- Render the implementation label shown in result tables. -/
def implementationLabel (record : BenchRecord) : String :=
  match lookupImplementationLabel? record.name implementationNameLabels with
  | some label => label
  | none =>
      match lookupImplementationLabel? record.method implementationMethodLabels with
      | some label => label
      | none => record.method

/-- Implementation label that includes the field only when rows mix field representations. -/
def implementationLabelInGroup (records : List BenchRecord) (record : BenchRecord) : String :=
  let label := implementationLabel record
  if (matchingString? records fun r ↦ r.field).isSome then
    label
  else if record.field == "KoalaBear.Field" then
    label
  else if record.field == "KoalaBear.Fast.Field" then
    label ++ " (fast KoalaBear)"
  else if record.field == "BabyBear.Field" then
    label
  else if record.field == "BabyBear.Fast.Field" then
    label ++ " (fast BabyBear)"
  else if record.field == "Goldilocks.Fast.Field" then
    label ++ " (fast Goldilocks)"
  else
    label ++ " (" ++ record.field ++ ")"

/-- Render a dispersion given in tenths of a percent as `±x.y%`. -/
def renderTenthsPercent (tenths : Nat) : String :=
  "±" ++ toString (tenths / 10) ++ "." ++ toString (tenths % 10) ++ "%"

/-- Render a record's sample dispersion as a percentage of its median.

Reads `n=1` where a benchmark could not be replicated at all, `(n=k)` where it
was replicated too few times for the spread to mean much, and `!k` where Tukey
labelled `k` samples as severe outliers. Outliers are labelled, never dropped;
the full per-sample vector is in the JSONL. -/
def renderSpread (record : BenchRecord) : String :=
  let stats := record.stats
  if stats.count ≤ 1 then
    "n=1"
  else
    let tenths :=
      if stats.medianPicos = 0 then 0 else 1000 * stats.madPicos / stats.medianPicos
    let base := renderTenthsPercent tenths
    let base := if stats.unreplicated then base ++ " (n=" ++ toString stats.count ++ ")" else base
    if stats.severeOutliers > 0 then base ++ " !" ++ toString stats.severeOutliers else base

/-- Per-unit cost column, present only when the group declares work units.

Picoseconds rather than a chosen unit: a per-unit figure is normally
sub-nanosecond, which is exactly where `chooseTimeUnit` would render it as
`0.000`. Not emitted into the JSONL — that file carries `work_units` and the
full statistics, and a consumer dividing for itself does not inherit the
truncation this column accepts for the sake of a readable table. -/
def perUnitColumn? (records : List BenchRecord) :
    Option (String × Bool × (BenchRecord → String)) :=
  match matchingNat? records (fun record ↦ record.workUnits) with
  | some units =>
      if units > 1 then
        some ("Per unit (ps)", true, fun record ↦ toString (record.stats.medianPicos / units))
      else
        none
  | none => none

/-- Columns rendered in a group result table after shared metadata is lifted out.

Warmup and sample count are columns rather than shared metadata lines because
calibration sizes each row separately: two rows of one group no longer agree on
either, so `matchingNat?` would silently drop both lines from every report. Only
the digest length is still shared by construction. -/
def groupResultColumns (records : List BenchRecord) (totalUnit avgUnit : TimeUnit) :
    List (String × Bool × (BenchRecord → String)) :=
  [
    ("Implementation", false, implementationLabelInGroup records),
    ("Warmup", true, fun r ↦ toString r.warmupIterations),
    ("Iterations", true, fun r ↦ toString r.measuredIterations),
    ("Samples", true, fun r ↦ toString r.stats.count),
    ("Total (" ++ totalUnit.label ++ ")", true, fun r ↦
      formatNanosInUnitOrAuto totalUnit r.totalNanos),
    ("Median (" ++ avgUnit.label ++ ")", true, fun r ↦
      formatNanosInUnitOrAuto avgUnit r.medianNanos)
  ] ++ keepSome [perUnitColumn? records] ++ [
    ("Spread", true, renderSpread)
  ]

/-- Shared metadata rendered before each benchmark group result table. -/
def renderGroupMetadata (records : List BenchRecord) (totalUnit : TimeUnit) : List String :=
  keepSome [
    renderSharedStringLine "Representation" records (fun r ↦ r.representation),
    renderSharedStringLine "Field / configuration" records (fun r ↦ r.field),
    renderSharedStringLine "Input shape" records (fun r ↦ r.inputShape),
    renderSharedNatLine "Checksum iterations" records (fun r ↦ r.checksumIterations)
  ] ++ [
    "- Total group time: `" ++ formatNanosWithUnit totalUnit (totalGroupNanos records) ++
      "`",
    renderChecksumStatus records
  ]

/-- Render one benchmark group result table. -/
def renderGroupResults (group : BenchGroup) : List String :=
  let records := group.records.toList
  let groupTotal := totalGroupNanos records
  let totalUnit := chooseTimeUnit (groupTotal :: records.map fun r ↦ r.totalNanos)
  let avgUnit := chooseTimeUnit (records.map fun r ↦ r.medianNanos)
  [
    "### " ++ group.title,
    "",
    "- Group key: `" ++ group.groupKey ++ "`",
  ] ++ renderGroupMetadata records totalUnit ++ [""] ++
    renderMarkdownTable (groupResultColumns records totalUnit avgUnit) records ++ [""]

/-- Render the runner OS and architecture line. -/
def renderRunnerLine (hardware : RunnerHardware) : String :=
  match hardware.runnerOs, hardware.runnerArch with
  | some os, some arch => "- Runner: `" ++ os ++ " " ++ arch ++ "`"
  | some os, none => "- Runner OS: `" ++ os ++ "`"
  | none, some arch => "- Runner architecture: `" ++ arch ++ "`"
  | none, none => "- Runner: unavailable outside GitHub Actions"

/-- Render an optional hardware metadata line. -/
def renderOptionalLine (label : String) (value : Option String) : Option String :=
  value.map fun value ↦ "- " ++ label ++ ": `" ++ value ++ "`"

/-- Render CPU topology metadata when enough fields are available. -/
def renderTopologyLine (hardware : RunnerHardware) : Option String :=
  match hardware.coresPerSocket, hardware.threadsPerCore, hardware.sockets with
  | some cores, some threads, some sockets =>
      some <| "- Topology: `" ++ cores ++ " cores per socket, " ++ threads ++
        " threads per core, " ++ sockets ++ " socket(s)`"
  | some cores, some threads, none =>
      some <| "- Topology: `" ++ cores ++ " cores per socket, " ++ threads ++
        " threads per core`"
  | some cores, none, _ => some <| "- Cores per socket: `" ++ cores ++ "`"
  | none, some threads, _ => some <| "- Threads per core: `" ++ threads ++ "`"
  | none, none, some sockets => some <| "- Sockets: `" ++ sockets ++ "`"
  | none, none, none => none

/-- Render the hardware section of the Markdown report. -/
def renderHardwareSection (hardware : RunnerHardware) : List String :=
  [
    "## Runner Hardware",
    "",
    renderRunnerLine hardware,
  ] ++ keepSome [
    renderOptionalLine "CPU" hardware.cpuModel,
    renderOptionalLine "Exposed CPUs"
      (hardware.logicalCpus.map fun cpus ↦ cpus ++ " logical CPUs"),
    renderTopologyLine hardware,
    renderOptionalLine "RAM" hardware.ramTotal,
    renderOptionalLine "Root disk" hardware.rootDisk,
    renderOptionalLine "Hypervisor" hardware.hypervisor
  ] ++ [
    ""
  ]

/-- Render the complete Markdown benchmark report. -/
def renderMarkdown (hardware : RunnerHardware) (preset : BenchPreset) (groups : Array BenchGroup) :
    String :=
  String.intercalate "\n" ([
    "# Evaluation Benchmark Report",
    "",
    "- Seed: `" ++ toString seed ++ "`",
    "- Preset: `" ++ preset.name ++ "`",
    "- Benchmark timings are informational and depend on runner hardware.",
    "",
  ] ++ renderHardwareSection hardware ++ [
    "## Results",
    ""
  ] ++ (groups.toList.map renderGroupResults).foldr List.append []) ++ "\n"

/-- Render one row of the validation report. -/
private def validationRow (group : BenchGroup) : String :=
  let records := group.records.toList
  let status :=
    if classesAgree records then
      let digests := (digestClasses records).filterMap fun cls ↦
        (matchingChecksum? (recordsInClass records cls)).map toString
      "agree | `" ++ String.intercalate "`, `" digests ++ "`"
    else
      "**MISMATCH** | -"
  "| `" ++ group.groupKey ++ "` | " ++ toString group.records.size ++ " | " ++ status ++ " |"

/-- Render the report for a `--validate-only` run.

Show whether each group's implementations agree on a digest. Ordinary workloads
are untimed; harness checks may retain samples through `forceTiming`. This report
omits timing values, including any harness samples. -/
def renderValidationMarkdown (preset : BenchPreset) (groups : Array BenchGroup) : String :=
  let mismatches := checksumMismatchGroups groups
  String.intercalate "\n" ([
    "# Benchmark Validation Report",
    "",
    "- Seed: `" ++ toString seed ++ "`",
    "- Preset: `" ++ preset.name ++ "`",
    "- Groups checked: `" ++ toString groups.size ++ "`",
    "- Mismatched groups: `" ++ toString mismatches.length ++ "`",
    "",
    "Ordinary workloads were not timed; harness checks may still record samples.",
    "Every implementation in a group is run over the same inputs and must agree",
    "on a digest; a disagreement means one of them is wrong. Run the benchmark",
    "workflow for workload timings.",
    "",
    "| Group | Rows | Implementations | Digest |",
    "| ----- | ---: | --------------- | ------ |"
  ] ++ groups.toList.map validationRow) ++ "\n"

end CompPolyBench
