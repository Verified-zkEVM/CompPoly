# Generated Files

This page records which paths are source of truth and which are derived outputs.

## Source Of Truth Table

| Path | Status | How it is maintained |
|---|---|---|
| `CompPoly.lean` | Generated and committed | Regenerate with `./scripts/update-lib.sh` after adding, renaming, or deleting `CompPoly/**/*.lean` files. Emitted in module form: `module`, blank line, one `public import` per file. |
| `CompPoly/Fields/*/Ext*/`*`CertData.lean` | Generated and committed | Rabin irreducibility certificate data for non-binomial extension moduli. Regenerate with `scripts/gen_rabin_certificate.py --p <p> --f=<coeffs> --lean <path> --namespace <NS>`; the exact command is recorded in each file's docstring. Do not hand-edit. Nothing in them is trusted — the kernel re-checks every step through `CompPoly.RabinCert.runChain`. |
| `CompPoly/Fields/Binary/BF64/BaseCertificate.lean` | Generated and committed | Same generator and same contract as the `CertData.lean` files above, for the degree-64 `GF(2)` base modulus of `BF64` rather than an `Ext*/` extension modulus — hence the different path and name. Regenerate with the `--p 2 --binary` command recorded in its docstring, which emits `ℕ` bitmasks instead of coefficient lists. Do not hand-edit; the kernel re-checks every step through `CompPoly.RabinCert.Binary.runChain`. |
| `CompPoly/Fields/Binary/Aes/Certificate.lean` | Generated and committed | Rabin certificate data for the AES modulus over `GF(2)`. Regenerate with the command in its module docstring. The lists are untrusted data. A consumer needs a kernel-checked certificate equation and soundness theorem for its polynomial. |
| The `certs` argument of `ghashPoly_irreducible` in `CompPoly/Fields/Binary/BF128Ghash/Basic.lean`, and the `certs*` lists in `tests/CompPolyTests/Data/Polynomial/RabinCertificateBinarySparse.lean` | Generated and pasted into hand-written files | Cofactor lists for `CompPoly.RabinCert.BinarySparse.check`. Regenerate each list with `uv run --no-project --python 3.12 python scripts/gen_rabin_certificate_binary_sparse.py <n> <e1> <e2> ...`, where `n` and the exponents are the first two arguments of the matching `check`. The script prints a `certs : List (ℕ × ℕ)` declaration, and `--name` renames it. The docstring of `ghashPoly_irreducible` records the GHASH command. Do not hand-edit the numbers. Nothing in them is trusted, because the kernel re-checks every cofactor. |
| `bench/out/` | Generated, not source | Produced by `lake exe CompPolyBench`; keep reports as local or CI artifacts. The whole directory is ignored by `bench/.gitignore`, so a benchmark run leaves the working tree clean. |
| `scripts/axiom_baseline.json` | Generated and committed | Kernel-level axiom/`sorry` regression baseline. Regenerate with `lake exe axiomsweep --update-baseline` after a built `lake build`; commit the diff in the same PR that intentionally adds or removes baselineable taint. Checked by the enforcing axiom-sweep CI step, and on a PR also by the base revision's sweep against the base revision's baseline, so growing it needs an approving review from a code owner; native-compiler trust cannot be baselined. |
| `CLAUDE.md` | Compatibility symlink | Must remain a symlink to `AGENTS.md`; do not replace it with a separate copy. |
| `.lake/` | Derived, not source | Local dependency cache and build output produced by Lake. Do not edit files here by hand. |
| `.lake/build/` | Derived, not source | Build artifacts from `lake build` and `lake test`. Safe to delete and regenerate. |

## `CompPoly.lean`

[`../../CompPoly.lean`](../../CompPoly.lean) is generated from tracked source files by
[`../../scripts/update-lib.sh`](../../scripts/update-lib.sh).

Use this workflow whenever the source tree changes:

```bash
./scripts/update-lib.sh
./scripts/check-imports.sh
```

Do not hand-edit `CompPoly.lean`; any manual edits will be overwritten the next time
the script runs.

## Rabin Certificate Data

`CompPoly/Fields/KoalaBear/Ext5/QuinticCertData.lean`,
`CompPoly/Fields/KoalaBear/Ext6/SexticCertData.lean`,
`CompPoly/Fields/Binary/BF64/BaseCertificate.lean`, and
`CompPoly/Fields/Binary/Aes/Certificate.lean` are emitted verbatim by
[`../../scripts/gen_rabin_certificate.py`](../../scripts/gen_rabin_certificate.py). The generator
writes a complete, compilable module — header, docstring with the regenerating command, and the
step lists — so the workflow after changing a modulus is:

```bash
uv run --no-project --python 3.12 python scripts/gen_rabin_certificate.py --p <prime> --f=<little-endian coeffs> \
    --lean <path to CertData.lean> --namespace <Field>.<Name>Cert
./scripts/update-lib.sh
```

Attach the coefficients with `--f=`: a modulus with a negative leading coefficient starts with
`-`, which the separated `--f <coeffs>` form parses as an option name.

The generator's exit code is its verdict: non-zero means the polynomial is reducible. Run
`uv run --no-project --python 3.12 python scripts/gen_rabin_certificate.py --self-test` to check the generator itself against
known-answer cases before trusting a new certificate.

The generator is not restricted to odd characteristic or to extension moduli:
`Binary/BF64/BaseCertificate.lean` is the `--p 2` case, certifying the degree-64 modulus that
defines `BF64` itself. It lives beside its field rather than under an `Ext*/` directory. It is
emitted with `--binary`, which writes each polynomial as a `GF(2)` bitmask for
`CompPoly.RabinCert.Binary` instead of a coefficient list. Otherwise it is the same output
under the same contract.

Regenerating an unchanged modulus is byte-identical, so these files are safe to re-emit as a
consistency check.

## Derived Build State

- `.lake/` and `.lake/build/` are generated by Lake and CI.
- `bench/out/results-*.jsonl`, `bench/out/report-*.md` and
  `bench/out/manifest-*.json` are generated benchmark outputs.
- Build-timing reports and timing-data artifacts produced by
  [`../../scripts/build_timing_report.sh`](../../scripts/build_timing_report.sh) are
  CI artifacts, not committed repo state.
- When debugging stale build issues, deleting `.lake/build/` and rebuilding resets
  local build artifacts. Do not commit changes from that directory.

## Documentation Compatibility Files

- `AGENTS.md` is canonical for agent-oriented tooling.
- `CLAUDE.md` exists only so tooling that looks for that filename lands on the same
  content.
- `uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py` is the enforcement point for the
  symlink and for local markdown links across the handbook.
