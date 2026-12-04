# CompPoly tests

This directory contains Lean test modules for regression and behavioral checks.

## Structure

Tests mostly mirror the `CompPoly/` hierarchy under the `CompPolyTests` namespace.
For example:

- library module: `CompPoly/Univariate/Raw.lean`
- test module: `tests/CompPolyTests/Univariate/Raw.lean`

Some tests are cross-cutting rather than one-to-one mirrors, and some mirror a
whole subtree rather than a single module (for example,
`tests/CompPolyTests/Fields/Binary/BF128Ghash/`).

## Running tests

Build all tests:

```bash
lake test
```

Build a single test module:

```bash
lake build CompPolyTests.Univariate.Raw
```

## Native startup and field arithmetic

`lake test` checks the Lean test modules. The separate `CompPolyNativeSmoke` executable checks
linked module initialization, AES/BF64/Ext3/GHASH arithmetic, the two-limb GHASH carrier against
the specification field, binary-tower powers, and packed coefficient accumulation. It also checks the backported `ByteArray` word accessors against bytewise Lean operations and runs the packed FFT over KoalaBear and BabyBear. On Linux with GNU `timeout`, run from the repository root:

```bash
lake build --wfail CompPolyNativeSmoke && (
  set -euo pipefail
  ulimit -v 8388608
  ulimit -c 0
  LEAN_NUM_THREADS=1 timeout --kill-after=5s 30s .lake/build/bin/CompPolyNativeSmoke
)
```

The build runs normally. Execution has an 8 GiB address-space limit, a 30-second deadline, and a
five-second termination grace period. These limits cover initialization before `main`, where
accidental full-field enumeration could otherwise exhaust memory. Each Lean task worker reserves
1 GiB of address space, and the parallel FFT checks start several, so the limit leaves room for
them; resident memory stays below 100 MiB. Arithmetic mismatches, startup
failures, resource exhaustion, and timeout all fail the command.

The executable checks a wrapping BF64 product, an Ext3 reference product, addition, and inversion
including zero. AES checks cover reduction, a reference product, an inverse vector, and generic
field inversion. The AES-to-GHASH embedding checks its generator image, multiplication,
inversion and zero. GHASH checks also exercise generic field inversion/division, large natural and
integer powers, casts, and rational scalar actions, including zero and even denominators. It prints
a success message only after every check passes. This is native
implementation evidence, not a proof of the compiler or a performance benchmark. Other platforms
can build the target; running it requires equivalent platform-specific resource limits.

The tower checks pass the field dictionary to a generic helper with inlining and specialization
disabled. They cover large natural and negative integer exponents, zero bases and exponents,
and a high bit at level 7. `CompPolyTests/Fields/Binary/Tower/Powers.lean` additionally checks symbolic
operation projections and agreement with the named raw binary-power routine. These checks
establish operation and execution behavior, not compiler correctness or a performance ranking.

The packed accumulation checks compare complete 128-bit output words against concrete tower
operations. They exercise arbitrary initial accumulators, empty and cancelling sums, both limbs,
the highest bit, and the generic coefficient-evaluation entry point. A same-width BF64/tower
counterexample checks that the two field presentations remain distinct. The corresponding
`CompPolyTests/Fields/Binary/Tower/ProductAccumulation.lean` regression also checks the universal
refinement statements and coefficient ordering.

### Packed FFT native storage

`CompPolyTests/NTT/NativeStorage.lean` and `CompPolyTests/NTT/Packed.lean` run as part of `lake exe CompPolyNativeSmoke`. Its compiled comparisons exercise the inline C of the backported `ByteArray` word accessors (`CompPoly/Data/ByteArray/Pack.lean`) against independent bytewise Lean operations, at every offset including out-of-range ones, and check that shared inputs are not mutated. These are checks of the runtime trust boundary; the packed FFT's batch stores and reads are Lean definitions over the accessors, covered with the FFT mathematics by the kernel refinement theorems. `Packed.lean` runs the packed FFT's compiled KoalaBear and BabyBear instances against the DFT specification and its parallel path against the sequential one.
