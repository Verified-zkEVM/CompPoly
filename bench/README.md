# Evaluation Benchmarks

This directory contains the compiled benchmark executable for CompPoly.

## Running

Run the benchmark from the repository root:

```bash
lake exe CompPolyBench
```

Presets:

```bash
lake exe CompPolyBench --large
lake exe CompPolyBench --medium
lake exe CompPolyBench --small
```

The default preset is `--large`. CI uses `--medium`.
Presets only change warmup and measured iteration counts; they do not change
which benchmark groups run.

List benchmark groups:

```bash
lake exe CompPolyBench --list
```

Run selected groups:

```bash
lake exe CompPolyBench univariate-low-product-koalabear
lake exe CompPolyBench --group univariate-low-product-koalabear --group additive-ntt-btf3-l2-r2
lake exe CompPolyBench --groups univariate-low-product-koalabear,additive-ntt-btf3-l2-r2
lake exe CompPolyBench --small univariate-low-product-koalabear
```

Output modes:

```bash
lake exe CompPolyBench --json-only univariate-low-product-koalabear
lake exe CompPolyBench --markdown-only --groups univariate-low-product-koalabear,additive-ntt-btf3-l2-r2
```

Output directory:

```bash
lake exe CompPolyBench --out-dir bench/out/mine --groups fields-koalabear-mul
```

## Output

Each run writes generated JSONL and Markdown reports under `bench/out/`, which
is created on demand and ignored in its entirety, or under the directory given
by `--out-dir`:

```text
bench/out/results-YYMMDD-HHMMSS.jsonl
bench/out/report-YYMMDD-HHMMSS.md
bench/out/manifest-YYMMDD-HHMMSS.json
```

Run ids have one-second resolution, so two invocations within the same second
would collide in one directory; `--out-dir` exists so a driver can give each
invocation its own.

The manifest records what produced the numbers — commit, whether the tree was
dirty, toolchain, preset and the budget it resolved to, seed, selection, and
host details — and is written for every run, `--validate-only` included. It is
a separate file rather than a header line in the JSONL, because every consumer
of that file assumes uniform records.

## Comparing Two Builds

`--compare` judges a candidate build against a baseline build from the results
files each wrote, one file per invocation. It measures nothing itself.

```bash
lake exe CompPolyBench --compare \
  --baseline bench/out/ab/run/baseline/1 --baseline bench/out/ab/run/baseline/2 \
  --candidate bench/out/ab/run/candidate/1 --candidate bench/out/ab/run/candidate/2 \
  --threshold 5 --out-dir bench/out/ab/run
```

Each path is a `results-*.jsonl` file or a directory holding some. Rows are
matched on `(group_key, name, digest_class, method)`, and each side's evidence
is its per-invocation `median_picos`. A row is `faster` when the ratio of the
two medians is at least `--threshold` percent (default 5) below one **and**
every candidate invocation beat every baseline invocation; `slower` is the
mirror image; everything else is `same`. Rows whose digests or work units differ
between the builds are `mismatch`, and a row absent from some file on one side
is `missing`. A candidate that is implausibly fast with an unchanged digest is
flagged `SUSPECT`. Harness rows, when present on both sides, are reported as
machine drift in the header.

Exit codes: `0` when every row was judged, whatever the verdicts; `1` when
nothing could be compared (a path that does not exist, a malformed file, sides
measured under different presets); `3` when at least one row is `mismatch` or
`missing`.

The intended driver is `scripts/bench-ab.sh`, which freezes a baseline binary,
runs both binaries turn about, and calls `--compare`; the loop built on it is
described in [`docs/wiki/autoresearch.md`](../docs/wiki/autoresearch.md).

By default, a run writes both files. A checksum mismatch is reported in the
Markdown report and makes the executable exit nonzero after writing artifacts.
Within each group, checksums are computed over the group's `digestPeriod` — the
period of its bodies in the iteration index, capped at `digestIterationCap`.

## What Is Measured

Roughly by area, with representative group prefixes:

| Area | Groups |
|---|---|
| Univariate evaluation and multiplication | `univariate-dense-*`, `univariate-sparse-*`, `univariate-mul-*`, `univariate-low-product-*` |
| Modular reduction | `univariate-mod-by-monic-*`, `univariate-monic-remainder-*` |
| Batch and many-polynomial evaluation | `univariate-batch-*`, `univariate-many-one-point-*` |
| Multilinear and multivariate | `multilinear-coeff-*`, `multilinear-hypercube-*`, `multilinear-many-mle-*`, `multivariate-dense-*`, `multivariate-sparse-*` |
| Bivariate | `bivariate-full-*` (evaluation and Kronecker-backed multiply), `bivariate-divlinear-*` and `bivariate-deflate-*` (linear-factor deflation) |
| Guruswami-Sudan decoding | `guruswami-sudan-core-*`, across dense / Lee-O'Sullivan interpolation and Roth-Ruckenstein / Alekhnovich root search |
| Univariate root finding | `univariate-roots-finite-field-*` |
| Additive NTT | `additive-ntt-btf*` |
| Extension fields | `fields-extension-*-mul`, `fields-extension-*-inv` |
| Binary tower fields | `fields-tower-bt128-coeff-eval`: `BitVec` spec vs packed-word implementation |
| Base-field arithmetic | `fields-{koalabear,babybear,mersenne31,goldilocks}-{mul,add,inv,pow}`: canonical `ZMod` vs native-word, latency and throughput |
| Four-limb field arithmetic | `fields-{bn254,bls12-381,bls12-377}-{mul,add}`, `fields-bn254-{square,inv,pow}`, `fields-secp256k1-{scalar,base}-{mul,add}`: canonical `ZMod` vs four-limb Montgomery |
| Scalar-field inversion | `fields-mont64x4-*-inv`: `ZMod` extended Euclid vs checked binary GCD vs Fermat |
| Binary tower scalar kernels | `fields-tower-bt{8,64,128}-{mul,square,inv}`: fast implementation only, matched with Binius by the Rust comparison |
| GHASH field | `fields-ghash-bf128-{mul,square,inv}`: two-limb kernel only, matched with Binius64 by the Rust comparison; `fields-ghash-bf128-add`: spec vs two-limb kernel |
| Multiplicative NTT | `ntt-{koalabear,babybear}-l*` over `n = 2^8 … 2^16`, plus `ntt-plan-koalabear` |
| Reed-Solomon encoding | `rs-encode-koalabear-l*`: definitional encoder vs the certified NTT one |
| Interpolation | `univariate-interp-koalabear-l*` (Lagrange vs subproduct tree vs NTT vs planned NTT), `univariate-interp-coset-*`, `univariate-barycentric-*` (generic vs closed-form weights) |
| Reed-Solomon decoding | `rs-gao-decode-koalabear-l*`: definitional Gao decoder vs `decodeNTT` / `decodePlan` |
| Schoolbook / NTT crossover | `univariate-mul-crossover-*`, degree<4 to degree<1024 |
| Raw multiplication by a short factor | `univariate-raw-mul-short-koalabear-{8,64,1024}`, `univariate-raw-mul-short-{bn254,int}-1024`: `C c` and `X - C a` on each side of a dense factor, as raw arrays and through `CPolynomial`, over KoalaBear's native-word representation, BN254 as `ZMod`, and `Int`; see the module docstring for the inputs and the sink |
| Balanced raw multiplication | `univariate-raw-mul-balanced-{bn254,int}-64`: two dense factors with 64 coefficients, in both orders |
| Harness self-check | `harness-floor`, `harness-canary`, `harness-chain-floor`, `harness-chain-linearity`: the harness measuring itself, see below |

Use `--list` for the authoritative set; the prefixes above drift as groups are
added.

Some groups run each implementation over both the canonical `ZMod`
representation and the native-word Montgomery representation, so the two appear as
separate rows in the same group and are cross-checked against each other. KoalaBear,
BabyBear, and the large scalar fields are covered this way:

```text
univariate-dense-koalabear    univariate-dense-babybear
univariate-mul-koalabear      univariate-mul-babybear
univariate-dense-bn254
univariate-dense-bls12-381    univariate-dense-bls12-377
```

## How A Benchmark Is Measured

`runTimedSpec` does two passes over each benchmark body.

The **validation pass** is untimed and folds a strong `Nat` digest
(`mixChecksum`) over the full result. It runs for `digestPeriod` iterations —
the period of the body in its iteration index, capped at `digestIterationCap`,
so the oracle sees every input without the pass costing as much as the
measurement it validates. This is what the group agreement check
compares, and it is the reason a wrong-but-fast implementation cannot be
benchmarked: a mismatch inside a group exits nonzero.

The **timed pass** folds each result through `sink : α → UInt64` instead. A sink
exists only to keep the result live so the body cannot be optimised away; its
value is never compared against anything. The default sink truncates the `Nat`
digest, which is free when that digest already fits a machine word. Pass an
explicit `sink :=` when it does not:

- carriers whose canonical value exceeds `2 ^ 63` — a `Nat` digest there
  allocates a bignum on most inputs (`sinkGoldilocksFast`, `sinkZMod`);
- aggregate results — sink a fixed-position sample rather than walking the whole
  structure, and make every row of a group sink the *same* shape, or the group's
  ratio measures the digests rather than the implementations.

Both rows of a group should carry comparable sink cost. Where a representation
makes that impossible — a `ZMod` element above `2 ^ 63` has no cheap word digest
while its fast counterpart does — the residual shows up in `harness-floor`
territory and the group's ratio is a lower bound on the real speedup.

### Chained bodies and the per-unit column

An operation of one or two nanoseconds cannot be measured one per timed
iteration: the harness floor is about the same size, and the operand-pool
idiom around it — `xs.getD (i % xs.size) unit` — is a boxed-`Nat` modulo, a
bounds check and a boxed array read, twice. So the field and kernel groups
perform their operation `workUnits` times per iteration, through the
combinators in `bench/CompPolyBench/Harness/Chain.lean`, and the report gains a
**Per unit (ps)** column dividing the median by that count.

Two shapes, reported separately because a prover is bounded by different ones
in different places, and named as Plonky3 names them:

- **latency** — each operation depends on the last, so the pipeline cannot
  overlap two;
- **throughput** — independent accumulators, so it can.

Every row of a group must agree on `workUnits`, because the count describes the
*problem* and not the implementation; a group whose rows disagree fails the
run. A per-unit number is **not** comparable with `harness-floor`, which is a
per-iteration cost: the chain floor for comparison is `harness-chain-floor`.

### Sampling and dispersion

A benchmark's cost is collected as a *set* of samples, not one total, and the
sizes come from the preset's wall-clock budget rather than from a written-down
iteration count. A calibration ramp times 1, 2, 4, … iterations until the
warmup budget is met — the ramp *is* the warmup — and its last step estimates
the per-iteration cost. That estimate fixes how many iterations make up a
`sampleNanos` sample, and `measureNanos` caps how many samples the row can
afford. Every sample replays the same iteration indices, so samples differ only
in machine state.

A consequence worth knowing: `Iterations` is no longer comparable between runs,
because it depends on how fast the machine was when the row was calibrated.
`Median` and `Spread` are the columns to compare.

Reports show the **median** sample as the headline number and a `Spread` column
holding the median absolute deviation as a percentage of the median:

| Spread | Meaning |
|---|---|
| `±2.4%` | normal: 20 samples, MAD 2.4% of the median |
| `±1.1% (n=3)` | replicated, but too few times for the spread to mean much |
| `n=1` | one iteration exhausted the budget; a single unrepeated sample |
| `±0.4% !2` | two samples were labelled severe Tukey outliers |

`n=1` rows carry no dispersion information at all and no ratio should be read
off them. They occur where a single iteration is already expensive; the fix is a
smaller input shape, not more iterations.

Outliers are **labelled, never dropped**, at the conventional Tukey fences of
1.5x and 3x the interquartile range. Labelling is suppressed when the
interquartile range is zero, since fences of zero width would mark every sample
that differs at all. The full per-sample vector is emitted as `samples_picos` in
the JSONL, along with `min`, `median`, `mean`, `p95`, `stddev` and `mad` in
picoseconds per iteration.

Warmup is at least one sample's worth of iterations regardless of the preset, so
no benchmark is measured entirely cold.

### Harness self-check

`harness-floor` times an empty body, giving the per-iteration cost of the loop
and the sink; every other benchmark's reported time sits on top of it.
`harness-canary` times a body with a known, non-eliminable cost and **fails the
run** if it does not exceed the floor by at least `canaryFloorRatio`. A benchmark
that has been optimised away otherwise looks exactly like a benchmark that got
very fast, and the canary is what tells the two apart. Both are measured whenever
either is selected, because the check is a comparison between them.

`harness-chain-floor` and `harness-chain-linearity` do the same two jobs for
chained bodies. The floor group carries the cheapest honest operation in both
chain shapes, so a per-unit number can be read against something; the linearity
group **fails the run** unless eight times the chain length costs at least four
times as much, which is what catches a chain the compiler has collapsed.

Both checks earn their keep. The chain floor's first operation was
`x ^^^ (x >>> 7)`, whose 64-deep block is algebraically the identity in
characteristic two, and LLVM found that: the row reported a sixteenth of a
cycle per operation *and the linearity check still passed*, because what
collapsed was each block rather than the loop over blocks.

## Determinism

Each group derives its own input generator from its key (`genFor`), so a group's
inputs do not depend on which other groups ran, or in what order. Concretely:

- `--group X` and `--groups X,Y` measure the same inputs for `X`, in either order;
- adding, removing or renaming a group changes nothing for any other group;
- the curated CI subset measures the same inputs as a full local run;
- a checksum is comparable across runs and across commits, so a change in one is
  a real change in behaviour rather than a change in the input schedule.

Checksums remain a cross-check between the implementations within a group; that
they are also stable across runs, and across presets, is what makes them usable
as regression fixtures. The digest length is the period of the group's bodies in
the iteration index, which is a property of the benchmark rather than of the
preset or the machine it runs on.

## Validation and timing in CI

Correctness and timing are separated, because only one of them is trustworthy on
a shared runner.

**Lean benchmark correctness gates every PR.** `lean_action_ci.yml` runs

```bash
lake exe CompPolyBench --medium --validate-only --groups "<curated set>"
```

which does the untimed digest pass and the group agreement check but collects no
samples. It takes about 29 seconds of CPU over the curated set and fails the run on a
digest mismatch or a collapsed harness canary. `--validate-only` is worth running
locally for the same reason: it is the fast way to ask whether an implementation
is still correct.

**Lean and Rust agreement has its own job.** After the Lean build passes, the
`Lean and Rust benchmark agreement` job runs the pinned Rust tests and compares
digests with `bench-fields.py --suite all --validate-only`.

**Timings run on demand.** `benchmarks.yml` produces them three ways: **Actions →
Benchmarks → Run workflow** with a preset and optional group list, a `/bench`
comment on a PR from a repo member, or automatically on any PR touching
`bench/**`. Results are posted as a PR comment and uploaded as an artifact.

For fork PR runs, the report is available in the Actions summary and artifact; automatic commenting is skipped because the token is read-only. Ordinary PR comments do not cancel benchmark jobs; only a new eligible benchmark job supersedes a running one.

They are kept out of the blocking path deliberately, though not for the reason
you might expect. *Within* one run the shared runner is actually steadier than a
busy laptop — median MAD 0.2% against 1.4% locally — but severe outliers are
about twice as common, and neither figure is the one a gate needs. What a
regression gate compares is **runs against each other**, on a runner whose CPU
model changes between runs, and no single run can measure that. Until it is
measured, the timings are advisory.

## The curated group set

Both tracks default to the group list in `bench/ci-groups.txt` — one key per
line, `#` comments ignored. Neither runs every registered group, so **a new group
must be added there to be covered**. An unknown key fails the run, so a renamed
group is caught rather than silently dropped.

## Rust field comparison

Run `python3 scripts/bench-fields.py --suite all --cpu 0` from the repository root on Linux. For scalar field suites, choose an available logical CPU: the driver pins itself and both runners there, builds Rust with one job, and runs Lean and Rust sequentially. It validates matching result digests and operation counts before five paired timing runs in alternating order. `--validate-only` skips timing; `--skip-build` requires a matching build record from a previous driver run.

| Suite | Selected fields and operations | Rust library |
| --- | --- | --- |
| `small-prime` (default) | KoalaBear, Mersenne31, Goldilocks: add/mul latency and throughput, inv/exp latency | Plonky3 0.4.2 |
| `large-prime` | BN254 scalar field: add/mul latency and throughput, inv/exp latency | arkworks 0.5.0 (`ark_bn254::Fr`) |
| `binary` | 8-, 64-, 128-bit Fan–Paar towers and the 128-bit GHASH field: mul latency/throughput, square/inv latency | Binius 0.2.0 for towers, Binius64 for GHASH, pinned Git revisions |
| `poly-eval` | One polynomial at one point: KoalaBear, Goldilocks, BN254 scalar; 2^12, 2^16, 2^20 coefficients | arkworks `ark-poly` 0.5.0 `DensePolynomial::evaluate`, Rayon 1.11 worker pool |
| `ntt` | KoalaBear forward and inverse NTT; 2^12, 2^16, 2^20 elements | Plonky3 0.4.2 (`p3-dft`, parallel feature) |
| `interpolate` | KoalaBear coset values evaluated at a degree-4 extension point; 2^12, 2^16, 2^20 rows × 1 and 16 columns | Plonky3 0.4.2 (`p3-interpolation`, parallel feature) |
| `lde` | KoalaBear batched coset low-degree extension in commitment order; 2^14 to 2^20 rows × 8 to 256 columns, blowup 2 and 4 | Plonky3 0.4.2 (`p3-dft`, `p3-monty-31`, parallel feature) |
| `all` | The 40 scalar cases plus polynomial evaluation, NTT, coset interpolation and LDE | All four libraries |

One Cargo project under `bench/rust/` shares the measurement and chain harness. Library-specific modules decode inputs and supply canonical checksums and cheap result sinks. Rust nightly-2026-02-26 is pinned for Binius’s x86 support, and Cargo.lock pins dependencies. The driver defaults `RUSTFLAGS` to `-C target-cpu=native` and, for timed runs, builds Lean with `lake build -Knative=true` to enable `-march=native`. It records the flags and the host instruction features. The separate cross-language CI job uses `--validate-only` with the default Lean build. Tables show fast Lean against Rust. The Lean harness also runs and validates the reference rows, including the GHASH specification and the recursive tower kernels, wherever those groups have a reference implementation.

The published cross-language timing reports for this stack use x86 hosts. Apple Silicon validation and the corresponding timing work are tracked in [#448](https://github.com/Verified-zkEVM/CompPoly/issues/448).

Each run creates an ignored `bench/out/fields-*` directory containing exact fixtures, raw samples, a machine/toolchain manifest, and `report.md` suitable for a PR comment. Timings are advisory, especially on a shared host.

### Inputs and field correspondence

`CompPolyFieldFixtures` exports pools in `field-coordinates-le-v1` format with an explicit `basis`. Prime-field operands use `canonical-integer`: fixed-width little-endian integers in `[0, p)`, with the modulus supplied separately. Binary operands use `fan-paar-tower`: little-endian tower coefficients in 1, 8, or 16 bytes, or `ghash-polynomial`: the 16-byte little-endian polynomial-basis word, whose bit `i` is the coefficient of `X^i` modulo `X^128 + X^7 + X^2 + X + 1`. Both have an empty modulus array. These coordinates are not characteristic-two field numerals. Rust checks the encoding, basis, width, field identity, and workload parameters before decoding. The full coordinate word contributes to the untimed checksum, including both limbs at 128 bits.

BN254 here means the **scalar** field with modulus `21888242871839275222246405745257275088548364400416034343698204186575808495617`, matching `ark_bn254::Fr`, not `Fq`. This common prime and canonical integer representation establish the correspondence. A binary field also needs the same basis on both sides, since equal bit patterns in different bases are different elements; matching digests over whole multiplication chains check it.

### Workloads

Rust matches existing Lean batch shapes: 1,280 small-prime add/mul operations, 320 BN254 additions/multiplications, or 64 inv/exp steps with an added constant between steps. Small-prime throughput updates ten lanes from their previous values and combines them with nine extra operations at the end. The reported divisors exclude that merge, matching Lean. Exp uses `0x5A5A5A5A`; inverse maps zero to zero. Only the final batch result is consumed. BN254's timed sink samples native Montgomery words, avoiding canonical conversion or serialization in the timed loop. Rust uses scalar library APIs with native CPU target flags. arkworks' parallel and `asm` features are off: with native target flags, LLVM's code for its field arithmetic beats its ADX/BMI2 assembly, which multiplied BN254 2.5× slower on Zen 5. On a CPU with GFNI, Binius runs 64- and 128-bit tower multiplication, squaring and inversion through GFNI; its 8-bit scalar path is a lookup table on every CPU. On a CPU with PCLMULQDQ, Binius64 multiplies and squares GHASH elements with carry-less multiplication instructions; Lean has no such instruction and multiplies in software.

BN254 inversion uses `FastField.invGcd`, the checked binary-GCD path, rather than the default Fermat inverse. Arkworks uses its field `inverse`. Each chain step adds the same fixed constant before inversion; zero maps to zero. BN254 exponentiation uses the same 32-bit exponent `0x5A5A5A5A` as the small fields, not a random full-width exponent.

BN254 add/mul throughput uses two independent chains with the same fixed second operand as latency, 160 steps per lane (320 operations total), four rounds unrolled per loop, and one final combining operation excluded from the divisor. This avoids the ten-lane ring’s excessive live state for multi-limb values. Small-prime throughput retains its ten-lane ring.

The BN254 throughput configuration was selected manually on Rust, then fixed identically in Lean. It is not selected independently per language or tuned during benchmark runs. Rust screening covered 1, 2, 3, 4, 6, and 8 lanes with 1, 4, and 8 rounds unrolled; two lanes avoided the spill overhead of wider configurations. Shortlisted unroll factors were checked again in the production Rust runner.

### Binary field workloads

`--suite binary` selects three tower representation boundaries, the 8-bit table base, a 64-bit machine word, and the two-word 128-bit carrier, and the 128-bit GHASH field. CompPoly's tower matches Binius's `BinaryField8b`, `BinaryField64b`, and `BinaryField128b`, from the original [Binius field library](https://github.com/IrreducibleOSS/binius/tree/47675e19c86c0fb676f75437073a77af8e337938/crates/field), because Binius64 has no tower field. CompPoly's `FastBF128Ghash` matches [Binius64](https://github.com/binius-zk/binius64/tree/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/field)'s `Ghash128b` in the same polynomial basis. The tower basis is not where binary-field hardware speed comes from: GFNI accelerates only the 8-bit products at the bottom of the tower recursion, while carry-less multiplication instructions multiply GHASH elements directly. CPU-supported instructions are enabled, but the workloads use scalar field types, not explicit packed SIMD batches.

Multiplication uses 64 dependent steps or two independent 32-step chains with the same fixed operand; the final combining multiply is timed but excluded from the divisor, identically in both languages. Inversion uses 64 dependent `inv(x XOR b)` steps, with zero mapped to zero. Squaring uses 63 dependent squares, unrolled seven at a time. Neither the block nor the complete chain is a whole Frobenius cycle at any selected size. No per-operation result accumulation occurs. The pool holds 64 deterministic full-width words, excluding zero and one to avoid trivial multiplication constants.

Lean's arithmetic refinements live in `Tower/Fast.lean` and `BF128Ghash/Fast/`; matching complete chain digests and operation counts establishes the runtime correspondence with Binius and Binius64.

### Build provenance

The driver records the source commit and source-content hash (including untracked, nonignored files outside the run's output directory), toolchain versions, named build settings, native CPU features, and hashes of every executable in `.lake/build/field-bench-build.json`. The build settings are a fixed list of compiler and Cargo variables, such as `RUSTFLAGS`, `CARGO_ENCODED_RUSTFLAGS`, `CARGO_BUILD_TARGET` and `CARGO_PROFILE_*`; the driver never copies the whole environment, so registry and cache credentials stay out of the record and the run manifest. The Rust executable is the one Cargo reports building, so `CARGO_TARGET_DIR`, `build.target-dir` and `build.target` cannot leave the driver running an older binary. `--skip-build` rejects missing or mismatched records and asks for a normal run; normal runs use Lake/Cargo’s incremental builds. The run manifest copies that build record instead of inferring binary provenance from the current environment. Sources and executable hashes are checked again after validation and timing.

### One polynomial at one point

Run `python3 scripts/bench-fields.py --suite poly-eval --cpus 1,2,3,4`. Supply distinct logical CPU IDs available on your machine; the number of workers equals the number of selected CPUs and must be a power of two, at least two for timed runs. `--validate-only` also accepts one CPU, for example on a host with one physical core; `evalFast` then evaluates the whole polynomial as one leaf on the calling thread. SMT siblings are allowed; the report distinguishes worker count from physical core count. Without `--cpus`, the driver selects one logical CPU per physical core, the largest power of two available and at most sixteen; SMT siblings are not used. `--suite all` includes this suite after scalar field benchmarks; `--cpu` selects the scalar core and `--cpus` selects the polynomial cores independently. `--validate-only` checks all cross-language/method result digests without collecting timings.

The table compares CompPoly's existing `evalHorner` with the new `evalFast`, and with arkworks' stock `DensePolynomial::evaluate` (`ark-poly` 0.5.0 with its `parallel` feature) on one thread and on the selected worker count. Each invocation evaluates one dense polynomial at one point. It cycles through four deterministic points across invocations, not a batch of points. The three coefficient counts are 4,096, 65,536 and 1,048,576; fields are KoalaBear, Goldilocks and BN254 scalar. The Lean rows use the fast field carriers. No reference-field or FFT timings are included.

`evalFast x p logWorkers` defaults to `logWorkers = 4` (sixteen blocks) and uses up to `2 ^ logWorkers` independent Horner leaves over contiguous coefficient ranges, without copying coefficients. No leaf is smaller than the kernel's `EvalKernel.minLeaf` coefficients (8,192 by default, 1,024 for BN254), so small polynomials are evaluated on the calling thread. It combines a lower and upper range as `upper * x^lowerLength + lower`, with explicit square-and-multiply powers. The calling thread walks down the lower edge of the split tree, spawning each upper subtree as a task, evaluates the lowest leaf itself and joins on the way back; spawned subtrees combine through `Task.bind`/`Task.map` without blocking a worker. `evalJoin` takes the spawned task as an argument, so the compiler cannot delay the launch past the inline work. `evalFast_eq_evalHorner` proves correctness over any semiring, including empty polynomials and uneven splits. It leaves `eval` and `evalHorner` unchanged.

Input decoding, polynomial construction, runtime pool creation and validation are outside timing. These are steady-state timings after validation and a 200 ms warmup, in both languages: with the 50 ms warmup of the scalar suites, the frequency governor had often not yet raised the clocks of idle worker cores, so short runs measured at reduced clocks; one-time input-sharing costs are excluded. Task scheduling, powers and joins are inside every timed evaluation. Rust uses a persistent Rayon pool with the same worker count. The whole measurement runs on a thread of that pool, so each timed call starts inside the pool, as Lean's calling thread evaluates a leaf itself. ark-poly splits the coefficients into one chunk per thread, runs Horner on each and scales each chunk by a power of the point, so with one thread it is plain Horner. Horner is pinned to the first selected CPU; parallel evaluation uses the whole set. For scaling experiments, pass logical CPU IDs on distinct physical cores; adding SMT siblings measures how the evaluators share a core, not scaling. Results report milliseconds per complete evaluation, median of paired run medians and between-run MAD, plus machine details. Small polynomials may lose to task overhead. Shared-host contention remains visible in the measurements.

The fixture files store four points followed by coefficients in ascending degree order, using fixed-width little-endian coordinates (4/8/32 bytes respectively). The deterministic generator uses seed `comppoly-poly-eval-v1:<field>` and nonzero canonical coordinates. Fixture hashes, source/build hashes, CPU affinity and worker counts are recorded in `manifest.json`. `CompPolyEvalBench` reads these inputs; `bench/rust/src/poly_eval.rs` calls ark-poly; `scripts/bench_poly_eval.py` extends the shared driver.

For these three fields, the Lean `evalFast` leaves use lazy multiply-add kernels. The Rust side has no matching kernel: stock `DensePolynomial::evaluate` runs Horner steps with arkworks' ordinary field multiplication and addition. `evalHorner` remains the Lean baseline using existing field operations. Import `CompPoly.Univariate.EvalFastFields` to select the proved field-specific `EvalKernel` instances. Goldilocks keeps an arbitrary 64-bit accumulator, KoalaBear maintains a residue below `2p` with one correction per step, and BN254 keeps a residue below `3p < 2^256` without any per-step conditional subtraction. Each leaf normalizes its result before the existing canonical joins. arkworks ships no KoalaBear or Goldilocks field, so the Rust side defines them with arkworks' generic Montgomery backend (`Fp64` via `#[derive(MontConfig)]`); those two rows compare against stock arkworks code, not against Plonky3-grade field arithmetic. BN254 uses `ark_bn254::Fr`.

BN254's Lean leaf carries four `UInt64` accumulator words through a loop indexed by `USize`, constructing a limb object only when the leaf returns. The modulus limbs and Montgomery inverse are parameters of that loop, which is marked `@[noinline]`: on the measured compiler, embedding the modulus constants disrupted recognition of widening multiplication. Keeping them as parameters yields native widening products without changing the four-round Montgomery schedule. The scalar loop is proved equal to the original array fold, including clipped/empty ranges; ranges beyond the machine-word index limit retain the original fold.

## KoalaBear NTT against optimized Plonky3

```bash
python3 scripts/bench-fields.py --suite ntt
python3 scripts/bench-fields.py --suite ntt --validate-only
```

This suite measures the proved Lean NTT `NTTFast.Packed` (`forwardPacked`/`inversePacked`) against Plonky3's `Radix2DFTSmallBatch<KoalaBear>` public `dft`/`idft` API, pinned to `p3-dft` 0.4.2. The Lean NTT is parallel, takes and returns packed Montgomery words, stored with the `ByteArray` word accessors proposed for Lean core, and has complete forward/inverse refinement theorems. Rust uses the library's optimized algorithm and native packed arithmetic; there is no custom Rust transform. Six workloads cover forward and inverse transforms at 2^12, 2^16 and 2^20 elements, with both implementations displayed in the report. The default budget is one worker per available physical core, at most sixteen and rounded down to a power of two; SMT siblings are not used, because they measure how each implementation shares a core rather than how it scales. `--cpus` chooses a power-of-two worker allocation; `--cpu` selects one worker. Plonky3's `parallel` feature and native SIMD are enabled. The separate cross-language CI job includes this NTT suite through `--suite all`.

Both sides consume and return natural-order arrays. Lean's transform internally uses bit-reversed spectra, so its ordering adapter is included in timing. Plonky3's public API includes its own ordering work. Twiddle tables and fixture decoding are outside timing; input copying, output disposal and inverse normalization are inside. This compares optimized implementations of the same mathematical transform, allowing different algorithms and arithmetic schedules.

Fixtures use canonical little-endian 32-bit coordinates: the certified root exported by Lean, followed by two input arrays. Rust verifies that root equals the library's selected root. The untimed pass checks the exact output length and rejects noncanonical Montgomery words before computing the digest. The timed sink reads four output positions. Validation covers tiny odd/even log sizes and large transforms. The Rust API contract test uses an independent direct transform to check root direction, ordering and normalization. Reports and build/fixture provenance, including the selected Rust implementation and packing width, are saved under the output directory.

### Lean NTT

Import `CompPoly.Univariate.NTTFast.Packed.Instances`. The transform is generic over the fast carrier `FastField p` of any `Mont32Field p`; calling it needs a `PackedNTT p` instance, which that module provides for KoalaBear and BabyBear. Precompute its twiddle tables once with `NTTFast.Packed.Plan.ofDomain domain log_bound byte_bound`, with proofs that `domain.logN ≤ 32` and `4 * domain.n < USize.size`. Then call `plan.forwardPacked words parallel` or `plan.inversePacked words parallel` on `domain.n` packed little-endian Montgomery words, like Plonky3's contiguous field vectors: `PackedRepr.encode` packs a field array and `PackedRepr.decode` reads one back. With `parallel` (the default) and from 2^15 elements, column tasks run the top two radix-four passes and sixteen leaf tasks the rest, each ending with a kernel that fuses the last four layers with the leaf's bit reversal, and sixteen tasks interleave the leaves into natural order; otherwise, and for smaller transforms, one leaf runs. `forwardPacked_correct` and `inversePacked_correct` prove both entry points equal to the mathematical DFT/inverse DFT for every domain-sized input and worker count. Timed calls include arithmetic, task joins, ordering and inverse normalization.

`LEAN_NUM_THREADS` sets the direct executable's worker budget, and the runner passes `parallel` when it is above one. The comparison driver uses the same fixtures and CPU allocation as Rust; packed inputs are encoded outside timing, as Rust's raw inputs are. Ordinary builds use inline C accessors with portable compiler flags. Timed driver runs add `-Knative=true` to select host CPU instructions. Use `lake -R` when switching Lake options manually. Rebuild host-tuned objects when moving the build to another machine.

The packed path uses the accessors in `CompPoly/Data/ByteArray/Pack.lean`, based on [lean4#14053](https://github.com/leanprover/lean4/pull/14053). The Lean refinement theorems use the bytewise definitions. The inline C must match those definitions. It uses four-byte `memcpy` operations and relies on exclusive ownership after copying a shared destination. Run `lake -R exe CompPolyNativeSmoke` to check it against independent bytewise operations on in-range and out-of-range offsets and shared inputs. Build with `lake -R -KpackedWordExterns=false build` for the Lean accessors, including for `#eval` without a shared library.

## KoalaBear coset interpolation against Plonky3

```bash
python3 scripts/bench-fields.py --suite interpolate
python3 scripts/bench-fields.py --suite interpolate --validate-only
```

This suite compares two Lean implementations with Plonky3's stock `p3_interpolation::interpolate_coset` (0.4.2) over `BinomialExtensionField<KoalaBear, 4>`. Each call takes a row-major `2^logN × width` matrix whose columns hold values of polynomials on the coset `s · ⟨ω⟩`, and returns every column's polynomial evaluated at a point of the quartic extension, by the barycentric formula `(zⁿ - sⁿ) / (n sⁿ) · ∑ᵢ xᵢ / (z - xᵢ) · p(xᵢ)`. `Montgomery.Native32.interpolateCosetPacked` reads the matrix as Montgomery words in a `ByteArray`, like Plonky3's `RowMajorMatrix`, and runs on parallel tasks; `Montgomery.Native32.interpolateCoset` is the sequential proved reference. `toSpec_interpolateCoset` proves the reference equal to `aeval z` of each column's polynomial, and `interpolateCosetPacked_eq` proves the packed version equal to the reference. All three compute the coset nodes, the inversions and the weights inside every call; Plonky3 uses its parallel feature and native SIMD.

Each fixture holds the subgroup root, the shift (KoalaBear's multiplicative generator `3`), two extension points that alternate between iterations, and the matrix, as canonical little-endian 32-bit words. The root must equal Lean's certified root and Plonky3's two-adic generator. `CompPolyInterpolateBench` and `comppoly-field-bench --interpolate` read the same fixture; full output digests agree before timing, including single-row and narrow matrices. Workers follow the same physical-core selection as the NTT suite, and every invocation warms up for 200 ms.

The packed version reads and writes words with the packed NTT's backported `ByteArray` word accessors and nothing else outside the kernel proof, so `interpolateCosetPacked_eq` and the accessors' compiled checks cover it.

## KoalaBear coset LDE against Plonky3

```bash
python3 scripts/bench-fields.py --suite lde
python3 scripts/bench-fields.py --suite lde --validate-only
```

This suite compares `NTTFast.Packed.LdePlan.cosetLde` (KoalaBear instance of the generic `Native.cosetLde`) with Plonky3's stock `TwoAdicSubgroupDft::coset_lde_batch` (0.4.2), followed by `bit_reverse_rows().to_row_major_matrix()` as in `TwoAdicFriPcs::commit`, for each of `Radix2DitParallel`, Monty31's `RecursiveDft` and `Radix2DFTSmallBatch`. Each call extends every column of a row-major `2^logH × width` matrix, the values of a polynomial on the subgroup of order `2^logH`, to the coset `3 · ⟨ω⟩` of order `2^(logH + bits)`, and returns the rows in bit-reversed order. The Lean side reads the matrix as Montgomery words in chunks of rows (`Native.rowChunks`, here one chunk) and returns row chunks, which a commitment hashes in parallel; `joinRows` copies them into one buffer. `Native.joinRows_cosetLde` proves the joined chunks equal to the specification `ldeSpec`: row `r` holds every column's Lagrange interpolant on the subgroup, at `shift · ω ^ bitrev r`.

Each fixture holds the root of the extended domain, the shift and two matrices that alternate between iterations, as canonical little-endian 32-bit words. The root must equal Lean's certified root and Plonky3's two-adic generator. `CompPolyLdeBench` and `comppoly-field-bench --lde` read the same fixture; full output digests of all four implementations agree before timing, including single-row, odd-height and narrow matrices. `--validate-only` checks the shapes of at most 2^20 input words, so that it fits a CI runner. Plans and twiddles are built outside timing; transposes, transforms and output assembly are timed. `coset_lde_batch` consumes its matrix, so each Rust call also copies the input on one thread inside timing. The Lean side reads its input in place, so the ratios favor Lean by that copy. Lean's ratios also exclude `joinRows`. Workers follow the NTT suite's physical-core selection.
