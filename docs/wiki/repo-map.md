# Repo Map

CompPoly is easiest to navigate by subtree and representation family, not by
individual file name.

## Main Surfaces

```text
CompPoly/
  Data/               shared helper lemmas and small support definitions
  ToMathlib/          local bridge lemmas and upstream-facing support code
  Univariate/         canonical computable univariate polynomials
    NTT/, NTTFast/      root-of-unity and coset transforms, interpolation, spec and optimized
    BatchEval/          batch evaluation and subproduct-tree interpolation
    Roots/              univariate root finding
    ReedSolomon/        Reed-Solomon encoding and Gao decoding
  Multivariate/       sparse computable multivariate polynomials
  Multilinear/        multilinear coefficient and evaluation representations
  Bivariate/          specialized `CPolynomial (CPolynomial R)` layer
    GuruswamiSudan/     list decoder: interpolation and root-finding backends
  LinearAlgebra/      matrix algorithms and tensor basis theory
  Fields/             concrete fields plus binary-field and additive-NTT stack
tests/                regression modules under `CompPolyTests`
bench/                benchmark executable, runner docs, and local reports
scripts/              repo utilities and validation helpers
.github/workflows/    CI entrypoints and automation
```

## Conceptual Layering

- `CompPoly/Data/` and `CompPoly/ToMathlib/` support the rest of the library with
  helper lemmas, notation, and bridge infrastructure.
- `CompPoly/Univariate/`, `CompPoly/Multivariate/`, `CompPoly/Multilinear/`, and
  `CompPoly/Bivariate/` are the main user-facing polynomial surfaces.
- `CompPoly/Fields/` contains both the general field catalog and the more specialized
  binary-field, GHASH, tower, and additive-NTT developments.
- The coding-theory stack cuts across three of those: `Univariate/ReedSolomon/` and
  `Bivariate/GuruswamiSudan/` are the decoders, `Univariate/Roots/` and
  `CompPoly/LinearAlgebra/` the engines they are built on. It is documented as one
  subject in [`coding-theory.md`](coding-theory.md) rather than by subtree.
- `tests/` mirrors the source tree when possible, but also contains cross-cutting
  regression modules for specialized subsystems.
- `bench/` contains the compiled benchmark entrypoint and benchmark-specific docs.

## Where To Start By Task

- Extending `CPolynomial`, quotient polynomials, or interpolation:
  start in `CompPoly/Univariate/`. Fast interpolation lives in three places:
  `NTT/Interpolation.lean` and `NTTFast/Interpolation.lean` on an NTT domain,
  `NTT/Coset.lean` and `NTTFast/Coset.lean` on its cosets, and
  `BatchEval/Interpolation.lean` on arbitrary nodes.
- Bounding stored coefficient buffers: the size equations of `smul`, `mulPowX`, `addRaw` and
  `mulRaw`, including the padding that multiplication retains, are in `Univariate/Raw/Ops.lean`.
  `Univariate/Raw/Size.lean` imports that module publicly and adds `size_C` and the bound
  `size_mulRaw_le`. These are representation-size facts, independent of canonical degree and
  execution cost. For canonical polynomials, `Univariate/Size.lean` bounds the stored
  sizes of constants, linear factors, sums, scalar multiples, differences and products.
  `CPolynomial.size_le_iff_degree_lt` relates an array bound to a degree bound at any
  cutoff, including zero. For a positive cutoff, `CPolynomial.size_le_iff_natDegree_lt`
  gives the same test with a natural number degree.
- Working on root-of-unity NTT evaluation, interpolation, or multiplication:
  start in `CompPoly/Univariate/NTT/` for shared domains/specifications and
  `CompPoly/Univariate/NTTFast/` for planned optimized transforms.
- Extending sparse monomial-based polynomial operations or `MvPolynomial`
  interoperability: start in `CompPoly/Multivariate/`.
- Working on Boolean-hypercube evaluation form, basis conversion, or multilinear
  equivalences: start in `CompPoly/Multilinear/`.
- Working on the specialized two-variable API or the `R[X][Y]` bridge:
  start in `CompPoly/Bivariate/`.
- Adding concrete fields, GHASH lemmas, tower-field infrastructure, or additive NTT:
  start in `CompPoly/Fields/`.
- Adding or changing a field extension (challenge fields, `F[X]/(X^d - W)`):
  start in `CompPoly/Fields/Extension/` and read
  [`field-extensions.md`](field-extensions.md).
- Reed-Solomon encoding, or unique decoding and its farness certificate:
  start in `CompPoly/Univariate/ReedSolomon/` and read
  [`coding-theory.md`](coding-theory.md).
- Guruswami-Sudan list decoding, or adding an interpolation or root-finding
  backend: start in `CompPoly/Bivariate/GuruswamiSudan/Context.lean` — the core is
  backend-parametric, so a new backend is a context instance.
- Univariate root finding over a finite field: start in `CompPoly/Univariate/Roots/`.
- Dense or polynomial-matrix work, including shifted row reduction: start in
  `CompPoly/LinearAlgebra/`.
- Moving a reusable support lemma that should not live next to one specific feature:
  start in `CompPoly/Data/` or `CompPoly/ToMathlib/`.
- Composing chosen finite coordinates along a natural-number-indexed algebra tower:
  use `CompPoly/Data/RingTheory/AlgebraTower/Coordinates.lean`. Its executable packing and
  coordinate vectors correspond to the basis in
  `CompPoly/Data/RingTheory/AlgebraTower/Basis.lean`; successor coordinate counts may vary.
  Both leaves support arbitrary comparable endpoints, with constant-count coordinates also
  presented on a `Fin` type whose size is a power of the successor count.
- Adding regression coverage: start in `tests/` and mirror the source namespace when
  possible.
- Updating benchmark coverage or reports: start in `bench/`.

## Navigation Notes

- For repository origins and attribution, see [project-history.md](project-history.md).
- `CompPoly.lean` is a generated umbrella import file, not a hand-maintained module
  index.
- The root [`../../README.md`](../../README.md) is a good public overview, but it is
  intentionally higher level than the source tree.
- The existing subtree READMEs are a good first stop for the surfaces that already
  have them:
  - [`../../CompPoly/Univariate/README.md`](../../CompPoly/Univariate/README.md)
  - [`../../CompPoly/Bivariate/README.md`](../../CompPoly/Bivariate/README.md)
  - [`../../CompPoly/Fields/README.md`](../../CompPoly/Fields/README.md)
  - [`../../CompPoly/LinearAlgebra/README.md`](../../CompPoly/LinearAlgebra/README.md)
- Large feature edits usually require reading one layer outward from the current
  file: for example, a multivariate API change often touches `MvPolyEquiv/`,
  while an additive-NTT change often spans `Domain`, `Intermediate`, `Algorithm`,
  `Impl`, and `Correctness`.
- Several subtrees split an algorithm from its proof by file-name convention
  (`Algorithm.lean` / `Correctness.lean`, or `Foo.lean` / `FooCorrectness.lean`).
  Where a fast variant exists, it is usually proved equal to the direct one rather
  than reproved — so state proofs against the direct definition and call the fast
  one.
