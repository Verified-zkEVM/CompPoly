# Benchmarking

How the compiled benchmark suite measures, what its output means, what to do
when adding a benchmark, and where the best time recorded so far for every
operation it covers is kept. [`bench/README.md`](../../bench/README.md) is the operator's guide —
invocation, presets, group selection, the group inventory — and
[`autoresearch.md`](autoresearch.md) is the optimisation loop. This page owns
the recurring guidance; the record that loop writes into, one section per
benchmarked component with every row tied to the commit whose build produced
it, is [`benchmark-best-times.md`](benchmark-best-times.md). The audit and
change log that produced the suite are frozen in
[`docs/bench-audit-2026.md`](../bench-audit-2026.md).

## The suite

`lake exe CompPolyBench` is a compiled executable under `bench/`, built from the
same library the proofs are about. It is organised in **groups**: one group is
one operation at one input shape over one field, such as
`fields-koalabear-mul` or `ntt-koalabear-l12`, and `--list` prints the
authoritative set (about a hundred and ten at the time of writing). A group
holds one or more **rows**, one per implementation of that operation. Where the
library has both a canonical definition and a fast twin, the group carries both
as rows: `ZMod` against the Montgomery word, the `BitVec` specification against
the packed tower, the definitional Reed-Solomon encoder against the certified
NTT one. Where it has only the fast implementation, the group is a single row.
Every row is executed twice, once to validate and once to time; see
[The two passes](#the-two-passes).

## Commands

```bash
lake build CompPolyBench
lake exe CompPolyBench --small                       # every registered group, timed
lake exe CompPolyBench --medium --validate-only      # correctness only, no timings
lake exe CompPolyBench --groups fields-goldilocks-mul
lake exe CompPolyBench --list                        # authoritative group keys
lake exe CompPolyBench --out-dir bench/out/mine <key> # somewhere other than bench/out
lake exe CompPolyBench --compare --baseline <dir> --candidate <dir>   # judge two builds
./scripts/bench-ab.sh run fields-goldilocks-mul      # freeze, interleave, compare
```

Output lands in `bench/out/`, which is created on demand and ignored in its
entirety. A checksum mismatch inside a group makes the executable exit nonzero
after writing its artifacts, and CI's validation step has no
`continue-on-error`, so a mismatch fails the run.

Comparing two builds of the library on one machine is the job of `--compare`
and its driver `scripts/bench-ab.sh`; the loop that uses them is
[`autoresearch.md`](autoresearch.md).

## Two tracks, because only one of them is trustworthy

The suite does two separable jobs. Keeping them apart is the difference between a
gate you can believe and a gate that fails on noise.

| | Correctness | Timing |
|---|---|---|
| What | digest pass, group agreement, harness canary | median, dispersion, outlier labels |
| Where | `lean_action_ci.yml`, **every PR** | `benchmarks.yml`, **on demand** |
| How | `--validate-only` over `bench/ci-groups.txt` | `--small`/`--medium`/`--large` |
| Cost | ~29s of CPU over the curated set, ~174s over all groups | minutes |
| Gates? | **yes**, fails the run | no, advisory |

`--validate-only` runs the untimed digest pass and the agreement check and
collects no samples, so it is deterministic and machine-independent. That is
exactly what a gate should be. It is also the fast local answer to "is this
implementation still correct".

Timings stay out of the blocking path, but the measured reason is not the
obvious one. On `ubuntu-latest` *within-run* dispersion came out **tighter** than
on a quiet local machine — median MAD 0.2% against 1.4% — while severe Tukey
outliers were about twice as common (56 of 172 rows against 27 of 286). A mostly
idle VM slice punctuated by preemption looks exactly like that.

Neither number is what a gate needs. A regression gate compares **runs against
each other**, on a runner whose CPU model varies between runs, and a single run
cannot measure that variance. So the timings are advisory because cross-run
comparability is unvalidated, not because the runner is jittery.

Three ways to get timings: **Actions → Benchmarks → Run workflow** with a preset
and optional group list; a `/bench` comment on a PR from a repo member,
optionally followed by a group list; or automatically on a PR touching
`bench/**`, since a change to the harness itself should be measured. Results
arrive as a PR comment and an artifact.

One thing the canary needs: it compares timed totals, so under `--validate-only`
it would pass vacuously against a zero floor. `runTimed` therefore takes a
`forceTiming` flag that the self-check sets, and the canary keeps running (~50ms)
in both modes. If you touch that path, break the canary body deliberately and
confirm a `--validate-only` run still fails.

## The two passes

Every benchmark body is executed twice, for different purposes, and confusing
them is the main way benchmark numbers go wrong.

The **validation pass** is untimed. It folds a strong `Nat` digest over the full
result, and it is what the cross-implementation agreement check compares. This is
why a wrong-but-fast implementation cannot be benchmarked here. It runs for the
period of the body in its iteration index (`digestPeriod`, capped at
`digestIterationCap`), and counts towards warmup, since it has already executed
the body.

The **timed pass** folds each result through `sink : α → UInt64`. A sink exists
only to keep the result live so the body cannot be optimised away; its value is
never compared against anything.

**A sink may only skip work the benchmark has already done.** Sampling a few
positions of a materialised `Array` is correct — the transform already computed
every element. Sampling a few positions of a `Fin n → α` is *not*: nothing has
been computed until an index is applied, so sampling makes that row do a fraction
of the work its counterpart does, and the group's ratio becomes meaningless.

Pass an explicit `sink :=` whenever the default `Nat` digest would allocate —
carriers whose canonical value exceeds `2 ^ 63` are the usual case. Both rows of
a group should carry comparable sink cost; where a representation makes that
impossible, the group's ratio is a lower bound on the real speedup.

## Presets

There are no iteration counts written beside benchmarks. A preset is a
wall-clock budget, and the harness sizes each row from it
(`bench/CompPolyBench/Harness/Budget.lean`):

| Preset | Warmup ramp | One sample | Samples | Cap per row |
|---|---:|---:|---:|---:|
| `--small` | 20 ms | 1 ms | 10 | 0.2 s |
| `--medium` | 50 ms | 1 ms | 20 | 2 s |
| `--large` | 200 ms | 1 ms | 50 | 60 s |

The sample length is the same at every preset on purpose: a sample is a mean
over `itersPerSample` iterations, so varying it would make `--small` and
`--large` report structurally different spread for identical code. Sample
count is the quality axis a preset varies; the cap is what lets workloads
costing seconds per iteration be replicated at all. `--medium` is what CI and
the A/B loop use, and what the tables in
[`benchmark-best-times.md`](benchmark-best-times.md) are measured at.

## Reading a result

The headline number is the **median** sample, not the mean and not a total. The
`Spread` column carries the median absolute deviation as a percentage of the
median:

| Spread | Meaning |
|---|---|
| `±2.4%` | normal |
| `±1.1% (n=3)` | too few samples for the spread to mean much |
| `n=1` | one iteration exhausted the budget; a single unrepeated sample |
| `±0.4% !2` | two samples labelled severe Tukey outliers |

**Never read a ratio off an `n=1` row.** Those benchmarks pin an input shape
large enough that one iteration exhausts the budget; the fix is a smaller shape,
not more iterations.

Outliers are labelled, never dropped. The full per-sample vector is emitted as
`samples_picos` in the JSONL, with `min`, `median`, `mean`, `p95`, `stddev` and
`mad` in picoseconds per iteration.

On a quiet local machine the median absolute deviation across replicated rows is
around 1.4% of the median, with a maximum near 5%. Treat differences below that
as noise, and expect a shared CI runner to be worse.

`Warmup` and `Iterations` come from the preset's wall-clock budget, not from a
number written down beside the benchmark: a calibration ramp times 1, 2, 4, …
iterations until the warmup budget is met, and its last step estimates the
per-iteration cost that sizes the samples. So **`Iterations` is not comparable
between runs** — it depends on how fast the machine was when that row was
calibrated. Compare `Median` and `Spread`. `manifest-<runId>.json` records the
commit, dirty flag, toolchain, budgets, seed and host for exactly this reason.

## The harness self-check

`harness-floor` times an empty body: the per-iteration cost of the loop and the
sink, which every other benchmark sits on top of. `harness-canary` times a body
with a known non-eliminable cost and **fails the run** if it does not clear the
floor by `canaryFloorRatio`.

The canary is not ceremony. A benchmark that has been optimised away looks
exactly like a benchmark that got very fast, and the difference is invisible in
the output. Anything that changes the timing path — inlining attributes,
specialisation, a new indirection between `runTimed` and the loop — should be
checked against the floor before and after.

Note that a function interposed between the specialisation boundary and the timed
loop must carry `@[specialize]`, or the closure indirection returns and the floor
rises by an order of magnitude.

## Determinism

Each group derives its generator from its key, so a group's inputs do not depend
on which other groups ran or in what order. `--group X` and `--groups X,Y` agree,
the CI subset agrees with a full local run, and digests are comparable across
runs and commits.

Digests remain preset-dependent, because the validation pass length derives from
the measured iteration count.

Record `name` is **not** unique, in two ways: `extension-mul` is emitted by the
ext4, ext5 and ext6 groups, and a chained group emits a latency row and a
throughput row under one name. Any tool comparing two result files must key on
`(group_key, name, digest_class, method)`, which is what `--compare` does.

## Comparing two builds

`CompPolyBench --compare` judges a candidate build against a baseline build
from the results files each wrote, one file per invocation, and
`scripts/bench-ab.sh` is its driver:

```bash
./scripts/bench-ab.sh freeze                     # build and keep the baseline binary
# ... edit the fast implementation, lake build ...
./scripts/bench-ab.sh run fields-koalabear-mul   # both binaries, turn about, then --compare
```

The driver runs the two binaries alternately for five rounds a side, appends
the harness groups so machine drift is measured alongside, and the comparison
reasons about the five invocation medians per side. A row is **`faster`** only
when the ratio of medians clears a threshold (5% by default) *and* every
candidate invocation beat every baseline invocation; `slower` is the mirror
image; everything else is `same`. A digest that differs between the builds is a
**`mismatch`** and exits 3: the candidate computes something else, and no ratio
is read. A candidate implausibly fast against the harness floor is flagged
**`SUSPECT`**. Harness drift outside ±10% means the machine was not steady and
the run is repeated rather than read.

The loop built on this is [`autoresearch.md`](autoresearch.md): one change per
iteration; the implementation's tests and the digest gate first, `bench-ab.sh run` as
the measurement second, and the refinement proof last, paid only for a change
that is `faster` without `SUSPECT`; revert otherwise. The trusted
code base does not move during it: a fast implementation is swapped in by
`@[csimp]` with an equality theorem, or by a twin definition with an `_eq_`
theorem, never by `@[implemented_by]` or `native_decide`.

## Adding a benchmark

1. Write a group runner returning a `BenchGroup`, and register it with
   `BenchTask.fromGroupRunner`. The `BenchGroupInfo` you pass is authoritative
   for the key and title.
2. Call `runTimedSpec` with a `BenchSpec` record. There is no iteration count to
   choose — the preset's budget and the calibration ramp size the row.
3. Give the row a `workUnits` if it performs its operation more than once —
   see "Chained bodies" below — and a `digestClass` if the group carries more
   than one comparison. Every row of a group must agree on `workUnits`, and
   must agree on a digest *within* each class; either disagreement fails the
   run.
4. Set `digestIterations` to the **period of the body in its iteration index**,
   via `digestPeriod`: 1 for a `fun _ ↦ …` body, the pool size for a body that
   cycles one. It must never depend on the preset or on anything the machine
   decides, or the digest stops being comparable across runs and fixtures become
   impossible. Truncating to the period is not a weaker check — iterations past
   one full cycle recompute a bit-identical result.
5. Make the body depend on `i`, through a value built at run time. There are
   two ways to lose this and both have happened here. A body that is a *closed
   term* is evaluated once and cached, and the row then reports its true cost
   divided by `itersPerSample` — see finding 2 in `docs/bench-audit-2026.md` §12.6, and
   the plan-construction group, which reported 32 ns for two sizes that differ
   by 14x. A body that is merely *loop-invariant* can be shared with a value
   computed outside the loop: the NTT forward group precomputed its spectrum
   with the same expression the reference row then timed, and that row reported
   6 ns for a `2^12` transform. Indexing a small pool by `i` closes both.
6. Give every implementation in a digest class the same `checksum`, so the
   agreement check is meaningful.
7. Supply a `sink` if the default would allocate, and make the group's rows
   symmetric under the rule above.
8. Add the key to `bench/ci-groups.txt` to have it covered by the correctness
   gate and by the default selection of the on-demand timing workflow. An
   unknown key fails the run, so a rename is caught rather than dropped.
9. New modules under `bench/` need no `./scripts/update-lib.sh` run; that script
   globs `CompPoly/*.lean` only, and the lakefile globs `CompPolyBench`
   submodules.

## Chained bodies

A field operation is one or two nanoseconds and the harness floor is about
1.8 ns, so a body that performs it once per iteration reports the harness. The
combinators in `bench/CompPolyBench/Harness/Chain.lean` perform it `workUnits` times
per iteration instead, and the report divides, giving the **per-unit** cost.
Two chain shapes are reported, named as Plonky3 names them: *latency*, where
each operation depends on the last, and *throughput*, with parallel accumulators (two for BN254 and the binary fields, ten for the others).

Three properties of those combinators are load-bearing, and the obvious
alternative is measurably wrong in each case:

- **No array.** `Subtype` erases to its payload but `Array` does not inherit
  that: every element is a `lean_object*`, and `lean_box_uint64` allocates. A
  one-cycle dependent chain cannot be fed from a pointer array.
- **No `for` with `let mut`.** `ForIn` threads one state value, so ten mutable
  locals become a nested `Prod`, which does not erase — nine allocations per
  round.
- **The operation is a direct argument of an `@[specialize]` runner**, never a
  structure field and never a `[Field F]` projection. Through a closure it is
  an indirect call per operation, which is more than the operation.

Two consequences for a call site. Bind a captured constant to a local before
building the operation lambda: a projection inside it is lifted into the
operation and costs a load and an unbox per round. And take `workUnits` from
`latencyUnits` / `throughputUnitsOf` rather than from the depth you asked for,
since the chains run whole unrolled blocks and round a bad depth down.

**Read the emitted IR when adding a chain.** `.lake/build/ir/**.c` should show
the specialised loop taking unboxed scalar parameters with no `lean_alloc_*`
in the body. `harness-chain-linearity` catches a chain that is not executed at
all; it does not catch one that is partly folded, and a chain of a
`GF(2)`-linear operation folds completely — see the note on `chainFloorStep`
in `bench/CompPolyBench/Harness/SelfCheck.lean`.

## Where things live

| What | Where |
|---|---|
| Harness (timing, budgets, statistics, chains, self-check) | `bench/CompPolyBench/Harness/` |
| Group definitions, by library layer | `bench/CompPolyBench/{Fields,Univariate,Multivariate,Multilinear,Bivariate}/` |
| CLI, group registry, report and JSONL writers | `bench/CompPolyBench/Setup.lean`, `bench/CompPolyBench/Common.lean` |
| `--compare` (reader, verdicts, rendering) | `bench/CompPolyBench/Compare/` |
| A/B driver | `scripts/bench-ab.sh` |
| Curated CI set | `bench/ci-groups.txt` |
| CI workflows | `.github/workflows/lean_action_ci.yml`, `.github/workflows/benchmarks.yml` |
| Run output (ignored by git) | `bench/out/` |

## External comparison targets

There is no public cycle-count to cite. "Competitive with industry" means
**same operation, same size, same CPU** against a pinned peer, SIMD off.
The full argument is [`docs/bench-audit-2026.md` §13](../bench-audit-2026.md#13-external-comparison-targets).

| Layer | Peer | "On par" |
|---|---|---|
| BabyBear / KoalaBear / Goldilocks / Mersenne31 field ops, multiplicative NTT, RS encode | Plonky3 (scalar kernel) | within ~2–5× |
| Binary towers, `clMul` / BF64, additive NTT | Binius (scalar / packed-off) | within ~2–5×, at `log n` ≈ 13–16 |
| BN254 / BLS12-381 / Pasta `mul` / `inv` | arkworks or gnark-crypto | within ~2–5× |
| Gao decode, Guruswami–Sudan | none | no production peer; do not invent one |

Do not compare against packed AVX-512 numbers, whole-prover benches,
zkalc, ZPrize, or ePrint cycle tables. Beat-`ZMod` is necessary and not
SOTA.

## Known gaps

Recorded so they are not rediscovered. The audit and plan live in
`docs/bench-audit-2026.md`.

- A handful of rows are still `n=1`, all of them workloads whose single iteration
  exhausts its budget. They need smaller input shapes, decided per benchmark; no
  harness change reaches that.
- No result storage or CI regression gate for run-time benchmarks; only build
  timing gets that treatment. What exists is a same-machine comparison of two
  builds, `--compare` driven by `scripts/bench-ab.sh`, which needs no stored
  history because it runs both binaries turn about.
- Per-row floor subtraction is not reported, because the floor is
  per-representation rather than global.
- No polynomial-matrix groups, and no `batchInverse` / `sumOfProducts` /
  `dot_array` — Plonky3 benchmarks those and CompPoly does not have them yet,
  so the feature comes before the measurement. No small-prime `square` group
  either, deliberately: `square` is `mul x x` on every small-prime carrier here, and
  Plonky3 has no field-level `square` benchmark for the same reason. Four-limb
  fields use a dedicated square kernel, measured by `fields-bn254-square`.
- The cubic extension `BF64.Ext3` has no group. The base field `BF64` has the
  `fields-bf64-*` groups. Its carrier states finiteness with `Finite` and
  `Nat.card`, not a global `Fintype` instance, so module initialisation does not
  enumerate its `2 ^ 64` elements.
- External comparisons cover field arithmetic only (see "Fields against Rust" below); the NTTs
  have no external yardstick yet. Peers and the "on par" bar live in
  [`docs/bench-audit-2026.md` §13](../bench-audit-2026.md#13-external-comparison-targets):
  Plonky3 (scalar, SIMD off) for the multiplicative NTT and Binius for the additive NTT.
  "On par" means within ~2–5× of those *scalar* kernels on the same CPU, not packed
  AVX-512 or a whole-prover bench. Do not cite published cycle tables.

## Fields against Rust

`scripts/bench-fields.py` compares the fast Lean field kernels with pinned Rust libraries on matched inputs; [the benchmark README](../../bench/README.md#rust-field-comparison) has the command, suites, workloads and pinned versions. Its tables report the median of run medians and the median absolute deviation between runs. They are same-machine library comparisons, not regression baselines: measure a change to a Lean kernel with `./scripts/bench-ab.sh`, as [`autoresearch.md`](autoresearch.md) describes.

### Four-limb kernel layout

The four-limb fast field keeps a few code-generation choices that its proofs do not see but its speed depends on:

- `FastField.mulKernel` and `FastField.squareKernel` in `CompPoly/Fields/Montgomery/Native64x4Field.lean` are `@[noinline]` so the modulus words stay dynamic parameters. Embedding them as constants stops Clang from recognising the widening products in Montgomery reduction. The `Native64x4` and `Scalar` definitions underneath stay inlineable for custom loops.
- `Native64x4.mulUnreduced` is the shared four-round product before normalisation, with all five limbs. `mulUnreduced_spec` gives its bound and Montgomery congruence; canonical multiplication applies `condSubWide`, and a lazy loop can defer that step.
- `Native64x4.squareCached` shares the ten distinct limb products of a square, and `squareCached_eq_mul` proves it equal to `mul` for arbitrary limbs. `FastField.square` calls `squareKernel` directly (proved equal to `x * x` by `square_def`). `powTrimmed` starts from the first selected power and skips the final unused square; both are proved against field exponentiation.
- Addition omits the impossible top carry when the modulus is below `2^255`; the modulus's top bit selects that path. `adc` and `sbb` combine their one-bit flags with OR, which makes the output range visible to code generation. `FastField.add` borrows its second operand, so a chain reuses its accumulator instead of allocating per step.
- The checked binary-GCD inverse runs its divsteps on `Int64` coefficients (`Montgomery.gcdInnerFast`). The candidate is verified before use and the proved Fermat fallback handles a rejection, so the signed-word kernel needs no proof of its own.

### Scalar limb API for specialized hot loops

`Montgomery.Native64x4.Scalar` in `CompPoly/Fields/Montgomery/Native64x4Defs.lean` exposes `add`, `sub`, `mul`, and `square` with separate `UInt64` limb arguments. These are inline entry points to the existing verified arithmetic, with the same input bounds and Montgomery representation. The first four arguments are the modulus limbs; multiplication and squaring also take the Montgomery negative inverse. Results are four-word tuples.

Immediately destructure each result and carry its words as separate loop parameters. Construct a `Limbs4` or field value at the boundary. For example, a multiplication step inside such a loop is:

```lean
let (r0, r1, r2, r3) := Montgomery.Native64x4.Scalar.mul
  q0 q1 q2 q3 negInv a0 a1 a2 a3 b0 b1 b2 b3
-- Continue with r0, r1, r2, r3 as separate scalar parameters.
```

The arguments are little-endian Montgomery residues, not canonical integers. Obtain the modulus limbs and negative inverse from `Mont64x4Field`; unpack existing fast field values through their `.val` limbs. Reconstructing a field value also requires the usual proof that the residue is below the modulus. The wrappers unfold directly to the existing operations, so their bounds and refinement lemmas remain applicable.

Inlining and immediate destructuring allow the compiler to eliminate the intermediate tuples and limb objects. Storing the tuple as the loop state, passing it through a non-inlined function, or calling through an unspecialized function argument can reintroduce boxing. Inspect generated code and measure the actual loop: eliminating allocations can still lose to register spills or code layout, particularly for multiplication.

A complete repeated-squaring loop illustrates the state layout:

```lean
open Montgomery.Native64x4

def repeatedSquare (q : Limbs4) (negInv : UInt64) (n : Nat) (x : Limbs4) : Limbs4 :=
  let rec go (n : Nat) (x0 x1 x2 x3 : UInt64) : Limbs4 :=
    match n with
    | 0 => ⟨x0, x1, x2, x3⟩
    | n + 1 =>
      let (s0, s1, s2, s3) := Scalar.square q.l0 q.l1 q.l2 q.l3 negInv x0 x1 x2 x3
      go n s0 s1 s2 s3
  go n x.l0 x.l1 x.l2 x.l3
```

## NTTs against Plonky3

`python3 scripts/bench-fields.py --suite ntt` compares the proved parallel KoalaBear NTT with Plonky3's parallel, SIMD `dft`/`idft`; [the benchmark README](../../bench/README.md#koalabear-ntt-against-optimized-plonky3) has the command, workloads, timing boundaries and the transform's API. Both sides get the same CPUs, one worker per physical core by default: SMT siblings measure how an implementation shares a core, not how it scales.

With the default build or the prebuilt release archive, `#eval` and `#guard` calls into the packed NTT fail unless Lean has loaded a shared library that provides the C word accessors. To evaluate without that library, build CompPoly from source with `lake -R -KpackedWordExterns=false build` and use that build in your project.

### Pipeline

The packed NTT (`NTTFast.Packed`) computes on packed 32-bit Montgomery words with vectorized kernels.

- **Columns, then leaves.** From 2^15 elements with `parallel`, the input is a `16 × n/16` matrix. `Columns.columnCount` column tasks (sixteen from 2^16) each copy a column range and run the top two radix-four passes, so a task's rows and twiddles stay in L2. Sixteen leaf tasks then run the remaining layers on one row each. Smaller transforms and a single worker run one leaf on the calling thread.
- **Fused last layers.** The leaves end in `lastHalf`, which runs the last four layers on eight sixteen-word blocks at once, one block per vector lane with broadcast twiddles, and writes natural-order lines, so the leaf's bit reversal costs no separate pass. An odd leaf runs its radix-two layer first (`pair16`) and then takes the same path.
- **Natural order.** Sixteen tasks interleave the leaves into natural order, each storing a contiguous range with `16 × 16` transposes (`naturalLeaves`). The inverse is the forward pipeline with the inverse twiddles; the leaves scale.
- **Tasks.** `CompPoly/Data/Tasks.lean` provides `spawnAll`, `spawnAfter` and `join`, whose `map_get_*` theorems state results as plain maps. Task results are `ByteArray`s, so a join is a byte copy.
- **Outputs in place.** Kernels store sixteen-word batches at a cursor into an output buffer pre-sized with zeros, rather than appending.

The timed comparison selects `-Knative=true` and uses `-mstackrealign` for the packed kernels on x86-64. Ordinary builds use portable compiler flags. The kernels are generic over `Mont32Field p` and `@[specialize]`; `CompPoly/Univariate/NTTFast/Packed/Instances.lean` compiles them once per field through a `PackedNTT p` instance, for KoalaBear and BabyBear; a new field needs one such instance. The unrolled kernels and their field-array models are generated by the macros of `CompPoly/Univariate/NTTFast/Packed/Unrolled.lean`, so a new kernel shape is a new generator.

### Proofs

`Packed.Plan.forwardPacked_correct` and `inversePacked_correct` in `CompPoly/Univariate/NTTFast/Packed/Plan.lean` state that the packed transform equals `NTT.Forward.forwardSpec` and the normalized `NTT.Inverse.inverseSpec` for every domain-sized input, parallel or not. `CompPoly/Univariate/NTTFast/Packed/ColumnsCorrectness.lean` proves the whole pipeline stage by stage against the field-level column transform. Kernel models keep the concrete and generic expression graphs apart, so butterfly algebra never unfolds the concrete field dictionary.

`PackedRepr` in `CompPoly/Data/ByteArray/Packed.lean` specifies the packed storage. The refinement theorems use the Lean accessors from `CompPoly/Data/ByteArray/Pack.lean`. Compiled builds use their inline C by default. `CompPolyNativeSmoke` exercises the compiled accessors on concrete inputs. See the [TCB policy](../../AGENTS.md#trusted-code-base-tcb-policy).

### Code-generation rules

These held for the kernels above; check the generated C or disassembly when a change does not behave as expected.

- **Machine indices in hot loops.** A `Nat` index converted to `USize` keeps a cold runtime call, around which LLVM spills every live vector register. Store at `USize` indices (`write16U`) and check a loop's whole range once (`inner16Loop`), not per batch.
- **Vectorize across blocks.** Kernels whose butterflies stay inside one sixteen-word block, and kernels written over record-valued helpers, compile to scalar code. Lanes must be independent blocks.
- **No boxed arrays across tasks.** The runtime marks a task's result as multithreaded element by element, under the task manager's lock, and an update to a multithreaded array copies it. Return `ByteArray`s.
- **Avoid power-of-two strided streams.** Sixteen equally aligned streams map to the same L1 sets; fused radix-sixteen passes and direct bit-reversed gathers lose for this reason.
- **Preallocate.** `Array.push` is an out-of-line call per element; write into a sized array with bounds-proved `uset`.
- **Fill zeros from a separate block.** Copying a buffer into itself makes the destination shared, so `PackedRepr.fillZeros` copies `zeroBlock`.
- **Realign the stack.** Without `-mstackrealign`, the kernels' 32-byte spills followed the inherited stack alignment, and identical kernels differed by 20% between builds.
- **Warm up parallel runs.** Idle cores take a few hundred milliseconds to raise their clocks, so the NTT suite uses the large preset's 200 ms warmup on both sides.

Measured and not kept: Shoup multiplication for fixed twiddles, depth-first sub-blocks within a leaf, pipelining the leaves in two waves, and a single pass that reverses and interleaves the leaves together.

## Coset interpolation against Plonky3

`python3 scripts/bench-fields.py --suite interpolate` compares `Montgomery.Native32.interpolateCosetPacked` and the sequential reference `interpolateCoset` over KoalaBear with Plonky3's `p3_interpolation::interpolate_coset` over the quartic extension; [the benchmark README](../../bench/README.md#koalabear-coset-interpolation-against-plonky3) has the command, fixtures and timing boundaries.

### Packed evaluation

`interpolateCosetPacked` ([`InterpolateCosetPacked.lean`](../../CompPoly/Fields/Montgomery/InterpolateCosetPacked.lean)) reads the matrix as raw Montgomery words:

- **Base-field weights.** For `t = z₀ - x`, `(z - x)⁻¹ = (b₀ + t b₁ + t² b₂ + t³) / N(t)`, where the extension constants `bₖ` depend on `z` only and `N(t)` is the norm of `z - x` (`Ext4.smul_inv_sub_ofBase`). Each row's weight is the four base-field values `x tᵏ / N`, only base-field norms need inverting, and a column's sum is `∑ₖ Sₖ bₖ` for four base-field sums `Sₖ`. A row costs about twelve base-field multiplications.
- **Blocks of 512 rows.** A forward pass stores each row's node, `t²`, norm and the prefix product of the norms in a scratch `ByteArray`; one Fermat inversion per block inverts the product; a backward pass overwrites each row with its four weights. 256-row blocks were up to 8% slower and 1024-row blocks up to 20%.
- **Lazy column sums.** `Montgomery.Native32.LazyAcc` holds an unreduced 64-bit sum below `p · 2^32`: each product of a raw word and a weight costs a multiplication, an addition and one conditional subtraction, and each block ends with one Montgomery reduction per sum. Four adjacent columns share each row's weights.
- **Tasks.** `2 ^ logTasks` row ranges run as tasks (eight by default; the benchmark runs one per worker), the caller taking the lowest, and their sums add up at the end. Sixteen tasks on eight cores ran 1.4× slower than eight.

The loops are generic over `Mont32Field p` with a `Binomial4 p` extension and `@[specialize]`d. As for the packed NTT, `interpolateCosetPacked` calls the class `PackedInterpolation p`, whose instances in `KoalaBear/InterpolateCoset.lean` and `BabyBear/InterpolateCoset.lean` compile them at the field's modulus; the timed driver builds them with `-Knative=true`. Without host CPU tuning, the four-column loop ran almost twice as slow. `lake exe CompPolyNativeSmoke` checks both instances against the reference.

### Proofs

`toSpec_interpolateCoset` proves the reference equal to `aeval z` of each column's polynomial, with its statement in `Ext4.Spec p`. `interpolateCosetPacked_eq` in [`InterpolateCosetPackedCorrectness.lean`](../../CompPoly/Fields/Montgomery/InterpolateCosetPackedCorrectness.lean) proves the packed version equal to the reference for every point off the coset, following the loops: the two passes as row updates of the packed buffer with the batch-inversion invariant, `dot4` as four `dot1` loops, `dot1` against a finite sum, then blocks, leaves and the task tree.

## Coset low-degree extension against Plonky3

`python3 scripts/bench-fields.py --suite lde` compares `NTTFast.Packed.LdePlan.cosetLde` with Plonky3's `coset_lde_batch`, in the bit-reversed row order that its FRI commitment commits; [the benchmark README](../../bench/README.md#koalabear-coset-lde-against-plonky3) has the command, fixtures and timing boundaries.

### Pipeline

In commitment order the output is `2 ^ bits` blocks of `h` rows, and block `t` is the coset `shift · ω ^ bitrev t · ⟨ω ^ 2 ^ bits⟩` in DIF order. So each column takes one unnormalized inverse transform and, per block, one DIF transform of its coefficients scaled by that block's coset table, with no padding and no reversal.

- **Row chunks in, row chunks out.** The input comes in chunks of consecutive rows of equal heights (`Native.rowChunks`), so that a caller producing rows in parallel need not join them. The result stays in row chunks; `joinRows` adds one copy of the output.
- **Transposes.** Tasks transpose row ranges into columns with `16 × 16` tiles, transform the columns, and transpose each block's rows back with `8 × 8` tiles as soon as its columns are done. `transposeRows` takes a range of columns, so that a caller can transpose and extend a wide matrix range by range and free each range's transposed rows early, and moves its tiles down a block of up to 1024 rows before across, so that each column receives four kilobytes per block instead of one line per sixteen rows.
- **Coset products.** An odd leaf multiplies each coefficient by its coset-table word as its radix-two layer reads it (`pair16Scaled`). An even leaf multiplies in a pass of its own: fusing the products into its first radix-four pass, twelve streams a power of two apart, ran 50% slower.
- **Generic fields.** `LdePlan p` and `Native.cosetLde` are generic over `Mont32Field p`, with `@[specialize]`d kernels. `LdePlan.cosetLde` calls the class `PackedCosetLde p`, whose KoalaBear and BabyBear instances live beside the `PackedNTT` ones in `CompPoly/Univariate/NTTFast/Packed/Instances.lean`. `lake exe CompPolyNativeSmoke` checks both instances against `ldeSpec`.

### Proofs

`Native.joinRows_cosetLde` ([`CosetLdeCorrectness.lean`](../../CompPoly/Univariate/NTTFast/Packed/CosetLdeCorrectness.lean)) proves the joined chunks equal to `ldeSpec`, each column's `CLagrange.interpolatePow` at `shift · ω ^ bitrev r`, and `LdePlan.joinRows_cosetLde` restates it for the class. The transposes ([`CosetLdeTransposes.lean`](../../CompPoly/Univariate/NTTFast/Packed/CosetLdeTransposes.lean)) are proved by covering: `Fill T S N g` says that `g` overwrites words only with their targets `T`, among them every word of `S`, and fills compose along folds, so tile kernels and edge loops that together cover the output compute it regardless of order and overlap. The transforms reuse the packed NTT's leaf proofs.

### Kernel rules

These also apply to the packed NTT kernels, which share them:

- **Reduce with an unsigned minimum.** Packed `add`, `sub` and `mul` correct their result with an unsigned minimum, which compiles to `vpminud`; `reduceOnce_eq` holds for every word.
- **Montgomery products by high words.** Packed `mul` subtracts the high word of `q p` from the high word of `x y`, with `q = x y p⁻¹ mod 2 ^ 32`, and corrects the sign with `sub`'s minimum (`mul_eq_reduceOnce`). The lanes stay in 32-bit vectors, four `vpmuludq` and two `vpmulld` per eight lanes.
- **Touch, then store with proved bounds.** A `ByteArray` store first checks that the array is unshared, and a copy call on the path of the first store makes the compiler spill every loaded value. `Native.touchLast` writes the buffer's last word back before the kernel loads anything, and `Native.store8` then stores with proved bounds, so no later store has a branch or a call. `lastHalf` and `tile8` work this way; `step16`, bound by the vector multiplier, and the strided `16 × 16` input tile did not gain from it.
- **Check a loop's range once.** `radix4Blocks`, `leaf16Blocks` and `mulWords` check their whole range once and run their loops on machine words, each with a refinement lemma by induction on the loop.
- **Last layers as passes.** The four final DIF layers of a forward leaf are four passes over the leaf (`leafStage8`, `leafStage4`, `leafStage2`, `leafStage1`), each kernel handling four sixteen-word blocks with one vector operation per lane group; they take about half the time of one kernel running all four layers. Their models splice with `splice8`, which keeps the size whatever the bounds.

Measured and not kept: eight-lane kernels, row-wise transforms over many columns at once, grouping several columns per task, `8 × 8` tiles for the input transpose, nested parallel transforms inside column tasks, and quotient factors `w p⁻¹` precomputed per twiddle.

## Polynomial evaluation against arkworks

`python3 scripts/bench-fields.py --suite poly-eval` compares sequential `CPolynomial.evalHorner` and multicore `CPolynomial.evalFast` with arkworks' stock `DensePolynomial::evaluate` (`ark-poly` 0.5.0, `parallel` feature), for one polynomial at one point, over KoalaBear, Goldilocks and BN254 scalar; [the benchmark README](../../bench/README.md#one-polynomial-at-one-point) has the command, worker selection, timing boundaries and fixture format.

`CompPoly/Univariate/EvalFast.lean` evaluates contiguous coefficient ranges as a task tree without copying them, and `evalFast_eq_evalHorner` and `evalFast_eq_eval` prove it correct over any semiring. `CompPoly.Univariate.EvalFastFields` provides proved `EvalKernel` instances whose leaves defer normalization: Goldilocks keeps an arbitrary 64-bit accumulator, KoalaBear a residue below `2p`, and BN254 a residue below `3p` through `Native64x4.mulUnreduced`. Each leaf returns a canonical value to the shared power-and-join tree.

### Scheduling and code-generation rules

- **The caller evaluates a leaf.** The benchmark gives Lean as many CPUs as workers, and the calling thread is still running when it spawns the leaves, so a woken worker can queue behind another until the first leaf finishes. The caller therefore walks the tree's lower edge, spawning each upper subtree, and evaluates the lowest leaf itself: `2 ^ depth` leaves need `2 ^ depth - 1` tasks.
- **Leaves have a minimum size.** A task costs more than a few thousand small-field Horner steps. `EvalKernel.minLeaf` (8,192 coefficients by default, 1,024 for BN254) caps the tree depth, and below twice that size the calling thread evaluates the whole range with the leaf kernel.
- **Keep BN254's modulus a parameter.** The BN254 leaf loops over four `UInt64` accumulator words with `USize` indices, behind a `@[noinline]` boundary that keeps the modulus limbs and Montgomery inverse dynamic. Embedding them as constants stops Clang from recognising the widening products, as for `FastField.mulKernel`.
- **Warm up parallel runs.** Both sides use the large preset's 200 ms warmup, as in the NTT suite.
