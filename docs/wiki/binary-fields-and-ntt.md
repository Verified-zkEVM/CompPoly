# Binary Fields And NTT

The `CompPoly/Fields/` subtree mixes a broad concrete-field catalog with a more
specialized characteristic-2 stack used for GHASH and additive-NTT work.

## Top-Level Layout

This page owns `CompPoly/Fields/Binary/` only:

```text
CompPoly/Fields/Binary/
  Common.lean
  Common/
    Arithmetic.lean
    CarryLessNat.lean
    WordDefs.lean
    Word.lean
  BF128Ghash/
    Arithmetic.lean
    Fast/
      Defs.lean
      WordMul.lean
      Kernel.lean
      Square.lean
      Basic.lean
      Bytes.lean
    Prelude.lean
    Basic.lean
    Impl.lean
  BF64.lean
  BF64/
    BaseCertificate.lean
    Basic.lean
    Fast/
      Defs.lean
      Kernel.lean
    Reduce.lean
    Impl.lean
    Bytes.lean
    Ext2.lean
    Ext3.lean
  Tower/
    Abstract/*
    Concrete/*
    Support/*
    Basic.lean
    Equiv.lean
    Impl.lean
    Prelude.lean
    TensorAlgebra.lean
  AdditiveNTT/
    AdditiveNTT.lean
    Domain.lean
    NovelPolynomialBasis.lean
    Intermediate.lean
    Algorithm.lean
    Impl.lean
    Correctness.lean
    Coset.lean
    CosetBridge.lean
    MulX.lean
```

For everything else under `CompPoly/Fields/` — the prime-field catalog, the
Montgomery fast paths, and the extension framework — see
[`../../CompPoly/Fields/README.md`](../../CompPoly/Fields/README.md), which is the
per-module source of truth, and
[`field-extensions.md`](field-extensions.md) for the odd-characteristic extension
architecture. That catalog is deliberately not duplicated here.

## Common Binary Infrastructure

[`Common.Arithmetic`](../../CompPoly/Fields/Binary/Common/Arithmetic.lean) provides width-generic
zero extension, carry-less multiplication, and the 128-bit multiplication and squaring helpers.
It imports neither polynomial quotients nor finite-field certificates.

[`Common`](../../CompPoly/Fields/Binary/Common.lean) reexports that arithmetic and adds the
polynomial interpretation, characteristic-two algebra, and correspondence proofs.

## AES byte presentation

`AesField` is the nominal `Ext` presentation over `ZMod 2` with modulus
`X^8 + X^4 + X^3 + X + 1`. Import
[`Aes.Arithmetic`](../../CompPoly/Fields/Binary/Aes/Arithmetic.lean) for executable arithmetic,
`ofBitVec`, `toBitVec`, and their inverse laws. Bit `i` is the coefficient of `X^i`.
Import [`Aes.Basic`](../../CompPoly/Fields/Binary/Aes/Basic.lean) for the certified `Field`,
characteristic two, cardinality 256, and quotient equivalence. The raw arithmetic module does
not import those proofs or the generated certificate.

A field numeral `(2 : AesField)` is zero; `AesField.ofBitVec (2#8)` is the polynomial generator.
This differs from the level-three binary tower despite their equal cardinalities. There are no
implicit conversions between those presentations or from raw bytes. An embedding into another
field requires a separately specified generator image and a proof that it satisfies the modulus.

[`Aes.Ghash`](../../CompPoly/Fields/Binary/Aes/Ghash.lean) supplies the executable ring
homomorphism `AesField.toGhash`. It sends the AES generator to GHASH polynomial-basis word
`0x0dcb364640a222fe6b8330483c2e9849`, and proves the root identity, generator image and
injectivity. Its actual function evaluates the eight coefficients; the quotient universal
property proves the homomorphism laws without introducing a new scalar-action instance.
Ordinary `map_add`, `map_mul`, `map_inv₀` and `map_pow` lemmas apply. The pinned implementations
selecting this root are referenced in the module docstring. This field embedding does not
establish a protocol's weight-basis or soundness conditions.

The degree-eight irreducibility proof uses the prime-power Rabin criterion
(`irreducible_of_rabin_prime_power` at `8 = 2 ^ 3`), checking Frobenius remainders at
exponents 256 and 16. Regenerate its certificate with the command recorded in
[`Aes.Certificate`](../../CompPoly/Fields/Binary/Aes/Certificate.lean).

## GHASH Surface

The GHASH model lives under `Binary/BF128Ghash/`.

- [`Arithmetic`](../../CompPoly/Fields/Binary/BF128Ghash/Arithmetic.lean) provides the nominal
  carrier, word maps, XOR addition, folded multiplication, and named inversion without
  polynomial quotients or irreducibility certificates. Its `@[csimp]` lemmas make compiled
  code run multiplication, squaring and inversion on the two-limb kernel; see
  [Compiled code](#compiled-code).
- [`../../CompPoly/Fields/Binary/BF128Ghash/Prelude.lean`](../../CompPoly/Fields/Binary/BF128Ghash/Prelude.lean)
  defines the GHASH polynomial and the `Nat`-based checker `checkDivStep` with its soundness
  theorem.
- [`../../CompPoly/Fields/Binary/BF128Ghash/Basic.lean`](../../CompPoly/Fields/Binary/BF128Ghash/Basic.lean)
  packages the field surface. It proves `ghashPoly_irreducible` by one kernel evaluation of
  `CompPoly.RabinCert.BinarySparse.check`
  ([`../../CompPoly/Data/Polynomial/RabinCertificateBinarySparse.lean`](../../CompPoly/Data/Polynomial/RabinCertificateBinarySparse.lean)).
- [`../../CompPoly/Fields/Binary/BF128Ghash/Impl.lean`](../../CompPoly/Fields/Binary/BF128Ghash/Impl.lean)
  reexports the arithmetic, proves its quotient correspondence, and assembles the canonical
  ring and field instances.
- `Fast/` holds `BF128Ghash.Fast.FastBF128Ghash`, a second carrier for the same field that
  stores the polynomial-basis word as two `UInt64` limbs. See
  [Two-limb GHASH carrier](#two-limb-ghash-carrier).

Use this area when the task is specifically about `GF(2^128)`, GHASH, or the
certificate-based proof strategy for binary-field arithmetic.

`BF128Ghash.ConcreteBF128Ghash` is a nominal carrier that stores two `UInt64` limbs. Use
`BF128Ghash.ofBitVec` to construct elements and `.toBitVec` to recover polynomial-basis
coordinates: bit `i` denotes the coefficient of `X^i`. These maps form `BF128Ghash.equivBitVec`; there is no implicit conversion to raw words
or the 128-bit binary tower. A field numeral such as `(2 : ConcreteBF128Ghash)` is zero, whereas
`ofBitVec (2#128)` denotes `X`. This coordinate interface does not specify a byte or wire format.

`square`, `powTwoPow`, and `invItohTsujii` take nominal elements. The deprecated names `pow_2k`
and `inv_itoh_tsujii` retain those same nominal signatures; callers with raw words must convert
explicitly. The former `ConcreteBF128Ghash_eq_BitVec` type equality is replaced by the coordinate
equivalence. Raw carry-less multiplication and reduction retain their word interfaces.

The generic `Field` dictionary uses the same executable multiplication and Itoh–Tsujii inverse
as the named operations. Natural and integer powers use binary exponentiation. Division and
rational scalar actions use total field inversion, so an even rational denominator maps to
zero in characteristic two. The legacy `instHDivConcreteBF128Ghash` and
`instDivisionRingConcreteBF128Ghash` names remain deprecated abbreviations; they no longer
register competing instances.

### Two-limb GHASH carrier

`FastBF128Ghash` has fields `lo` and `hi`: bit `i` of `lo` is the coefficient of `X^i`, and
bit `i` of `hi` is the coefficient of `X^(64 + i)`. Multiplication is Karatsuba over the limbs.
Each 64-by-64 carry-less product comes from sixteen integer multiplications of operands masked
to every fourth bit (`BinaryField.bmul64`, after BearSSL's `ghash_ctmul64`). The high half of a
product is the low half of the product of the bit-reversed operands, reversed again and
shifted right by one bit (`BinaryField.bmul64Hi`). These word kernels live in
`Common/WordDefs` so that other binary fields stored in machine words can call them. This Karatsuba layout over bit-reversed operands also follows BearSSL's
`br_ghash_ctmul64`. Two folds with `X^128 = X^7 + X^2 + X + 1` reduce the 256-bit product. Only
this reduction differs from BearSSL, which works in the bit-reflected basis. The adapted
BearSSL code keeps its MIT notice in the headers of `Common/WordDefs` and `Fast/Defs` and in
`NOTICE`. Squaring multiplies nothing: the carry-less square of a word moves bit `i` to bit
`2 i`, so `BinaryField.spread32` spreads each 32-bit quarter of the limbs into one limb of the square before the reduction.
Inversion runs the Itoh–Tsujii chain of `invItohTsujii`, which squares with `square` and
multiplies with this multiplication. Natural powers use binary exponentiation, which also
squares with `square`.

The modules split runtime code from proofs:

- [`Common/WordDefs`](../../CompPoly/Fields/Binary/Common/WordDefs.lean) has no imports. It
  defines the word kernels `bmul64`, `rev64`, `bmul64Hi`, `spread32` and `lowWord` in the
  namespace `BinaryField`.
- [`Fast/Defs`](../../CompPoly/Fields/Binary/BF128Ghash/Fast/Defs.lean) imports only
  `Common/WordDefs`. It defines the carrier and every runtime operation, so a native
  executable links the kernel without compiling Mathlib to C. Only the small maps `zero`, `one`, `add`, `ofNat` and `toNat`
  expose their bodies. The proof modules read the other bodies through `import all`.
- [`Common/CarryLessNat`](../../CompPoly/Fields/Binary/Common/CarryLessNat.lean) defines the
  carry-less product of natural numbers, `carryLessMulNat`, and relates it to
  `carryLessMul` on bit vectors. `testBit_carryLessMulNat_self` states that a square spreads
  the bits to the even positions.
- [`Common/Word`](../../CompPoly/Fields/Binary/Common/Word.lean) proves `toNat_bmul64`,
  `testBit_rev64`, `toNat_bmul64Hi`, `testBit_spread32` and `lowWord_eq`. It checks the bit
  positions of every `spread32` stage with `decide`. It imports no polynomial ring.
  [`Fast/WordMul`](../../CompPoly/Fields/Binary/BF128Ghash/Fast/WordMul.lean) keeps the old
  `BF128Ghash.Fast` names of these definitions and theorems as deprecated aliases.
- [`Fast/Kernel`](../../CompPoly/Fields/Binary/BF128Ghash/Fast/Kernel.lean) proves
  `FastBF128Ghash.toNat_mul`: the kernel computes
  `ghashReduceNat (carryLessMulNat a b 128)`. It imports no polynomial ring or quotient, so
  `Arithmetic` can import it.
- [`Fast/Square`](../../CompPoly/Fields/Binary/BF128Ghash/Fast/Square.lean) proves
  `FastBF128Ghash.toNat_square`, and therefore `FastBF128Ghash.square_eq_mul`.
- `Arithmetic` connects the kernel to the specification (`toNat_reduce_clMul`) and proves
  `ofFast_mul`, `ofFast_square` and `ofFast_inv`.
- [`Fast/Basic`](../../CompPoly/Fields/Binary/BF128Ghash/Fast/Basic.lean) proves the
  homomorphism lemmas `toConcrete_add`, `toConcrete_mul`, `toConcrete_inv` and
  `toConcrete_npow`, builds the `Field` instance by transport, and defines
  `ringEquiv : FastBF128Ghash ≃+* ConcreteBF128Ghash`.
- [`Fast/Bytes`](../../CompPoly/Fields/Binary/BF128Ghash/Fast/Bytes.lean) gives the carrier the
  codec of `ConcreteBF128Ghash` and proves the agreement lemma `toByteArray_toConcrete`.

#### Compiled code

`ConcreteBF128Ghash` stores the two limbs of a `FastBF128Ghash`: `ofFast` is its constructor
and `toFast` its projection. The compiler represents a structure with one field by that field.
An element is therefore one object with two machine words, and `toFast` and `ofFast` cost
nothing. `ConcreteBF128Ghash.toBitVec` and `ofBitVec` are definitions that convert to and from
a `BitVec 128`, and `toBitVec_ofBitVec`, `ofBitVec_toBitVec`, `toNat_toBitVec`,
`toFast_ofBitVec`, `toBitVec_add` and `toFast_mul` relate the two views.

The specification operations stay on bit vectors, and compiled code runs the two-limb kernel
on the stored limbs. Addition is limbwise exclusive-or. `Arithmetic` declares
`mul_eq_mulFast`, `square_eq_squareFast`, `powTwoPow_eq_powTwoPowFast` and
`invItohTsujii_eq_invFast` as `@[csimp]` lemmas, and `Impl` declares `npow_eq_npowFast`. Each
replaces a specification operation by the kernel operation on `toFast`. The compiler applies a
`@[csimp]` lemma only to code compiled while the lemma is in scope, so a lemma declared in a
downstream module would miss the definitions that have already been compiled. In
`Arithmetic`, `mul_eq_mulFast` precedes the `Mul` instance, `square_eq_squareFast` precedes
`powTwoPow`, `powTwoPow_eq_powTwoPowFast` precedes `invItohTsujii`, and
`invItohTsujii_eq_invFast` precedes the `Inv` instance. In `Impl`, natural powers are the
named `BF128Ghash.npow` (still `npowBinRec`), `npow_eq_npowFast` precedes the `Ring` instance,
and the `Field` instance sets `zpow := zpowRec` over `npow`. Modules that import `Arithmetic`,
including `Impl`, `Bytes` and `Aes.Ghash`, see the lemmas too.

A `BitVec 128` is a heap bignum at runtime. A carrier that stored one would convert to limbs
and back on every compiled operation, and those conversions cost more than the kernel.

The `Field` instance proves `zpow_neg'` with `BF128Ghash.zpowRec_negSucc` rather than `rfl`.
With `rfl`, the kernel check of that field did not finish in two minutes. The lemma states the
equation for an arbitrary `Inv`, so its own `rfl` proof never meets `invItohTsujii`.
`Fast.Defs` exposes the derived `DecidableEq` of `FastBF128Ghash`, so `decide +kernel`
still compares concrete elements, as in `AesField.ghashRoot_relation`.

[`Routing/Check`](../../tests/CompPolyTests/Fields/Binary/BF128Ghash/Routing/Check.lean)
walks the compiled IR of the definitions in `Routing/Downstream`, a module that imports only
`Impl`. They include generic `@[specialize]` folds instantiated at `ConcreteBF128Ghash`. The
test fails if one of them reaches a specification operation, `toBitVec`, `ofBitVec` or any
`BitVec` declaration, or misses its kernel (`squareFast` for squares and
`FastBF128Ghash.npowGo` for powers). It covers those definitions only, not every call site.

## Polynomial-Basis GF(2^64) Surface

`Binary/BF64/` builds `GF(2^64)` as the flat quotient
`GF(2)[x] / (x^64 + x^4 + x^3 + x + 1)`, together with its degree-two extension
`GF(2^128)` and its degree-three extension `GF(2^192)`.

This is a *different presentation* from the `GF(2^64)` that appears as level 6 of
`Binary/Tower/`. The tower builds it by iterated quadratic extension, so the two use
different bases and their bit-level encodings disagree — on the same bit patterns, `2 * 3`
is `6` here and `1` in the tower's rung. Neither substitutes for the other wherever the
encoding is observable.

- [`../../CompPoly/Fields/Binary/BF64/BaseCertificate.lean`](../../CompPoly/Fields/Binary/BF64/BaseCertificate.lean)
  holds generated Rabin certificate data as `GF(2)` bitmasks, checked by
  `CompPoly.RabinCert.Binary`; regenerate it with
  [`../../scripts/gen_rabin_certificate.py`](../../scripts/gen_rabin_certificate.py)
  `--binary` rather than editing it.
- [`../../CompPoly/Fields/Binary/BF64/Basic.lean`](../../CompPoly/Fields/Binary/BF64/Basic.lean)
  defines the modulus, proves it irreducible, and gives the quotient model `BF64Quot` with
  its cardinality. Degree 64 is composite, so `irreducible_of_rabin_prime_power` is used
  at `64 = 2 ^ 6`, with the field size as the numeral `2` via `ZMod.card 2`; the collapsed
  prime-degree form is unsound here. See [`field-extensions.md`](field-extensions.md) on why the
  field size enters as a numeral.
- [`../../CompPoly/Fields/Binary/BF64/Fast/Defs.lean`](../../CompPoly/Fields/Binary/BF64/Fast/Defs.lean)
  is the runtime word kernel `BF64.Fast`, which imports only `Common/WordDefs`. See
  [Compiled `BF64` code](#compiled-bf64-code).
- [`../../CompPoly/Fields/Binary/BF64/Fast/Kernel.lean`](../../CompPoly/Fields/Binary/BF64/Fast/Kernel.lean)
  proves that the word kernel computes the reduced carry-less product (`BF64.Fast.toNat_mul`)
  and square (`BF64.Fast.toNat_square`). It imports no polynomial ring.
- [`../../CompPoly/Fields/Binary/BF64/Reduce.lean`](../../CompPoly/Fields/Binary/BF64/Reduce.lean)
  folds a 128-bit carry-less product back into 64 bits using the reduction constant `0x1B`.
  `BF64.toNat_reduce` states that this specification reduction is the kernel's
  `BF64.Fast.bf64ReduceNat` on natural numbers.
- [`../../CompPoly/Fields/Binary/BF64/Impl.lean`](../../CompPoly/Fields/Binary/BF64/Impl.lean)
  carries the nominal field elements, each storing a `UInt64` word of polynomial-basis
  coordinates, their quotient bridge, and the `CommRing` / `Field` instances built around an
  Itoh-Tsujii inverse.
- [`../../CompPoly/Fields/Binary/BF64/Ext2.lean`](../../CompPoly/Fields/Binary/BF64/Ext2.lean)
  instantiates the extension framework at `y^2 + x·y + 1`, the field `E` of leanVM. A
  quadratic is irreducible when it has no root; the proof reduces a root to a trace condition
  that the kernel evaluates.
- [`../../CompPoly/Fields/Binary/BF64/Ext3.lean`](../../CompPoly/Fields/Binary/BF64/Ext3.lean)
  instantiates the extension framework at `y^3 + y + 1`, whose irreducibility needs no
  certificate.

Use `BF64.ofBitVec` to construct polynomial-basis words and `BF64.toBitVec` to recover them;
the maps are inverse and introduce no implicit conversion to another field presentation.
`BF64.ofUInt64` and `BF64.toUInt64` do the same for the stored machine word, and
`BF64.toNat_toBitVec` states that both read the same natural number.
For example, `BF64.ofBitVec (2#64)` denotes `X`, while `(2 : BF64)` is zero. Raw reference
vectors must use the coordinate constructor rather than field numeral casts.

`BF64`, `BF64.Ext2` and `BF64.Ext3` expose proof-only `Finite` instances and the cardinality
theorems `BF64.nat_card_bf64`, `BF64.nat_card_ext2` and `BF64.nat_card_ext3`. They provide no
default enumeration dictionary. A proof that needs `Fintype` can choose `Fintype.ofFinite`
locally; `card_bf64`, `card_ext2` and `card_ext3` then apply to that chosen enumeration. Arithmetic does not enumerate these enormous fields.
The [native startup test](../../tests/README.md#native-startup-and-field-arithmetic) checks
linked initialization and actual base/extension arithmetic under resource bounds.

The instances here are assembled field-by-field on purpose: a transport such as
`Function.Injective.commRing` takes the bridge as *data* and would make the arithmetic
noncomputable, which would also break `Ext2` and `Ext3`. The `#guard` checks in
[`../../tests/CompPolyTests/Fields/Binary/BF64.lean`](../../tests/CompPolyTests/Fields/Binary/BF64.lean)
run the compiled arithmetic and fail the build if that ever regresses.

### Compiled `BF64` code

An element stores its polynomial-basis word as a `UInt64`, so compiled code passes it as an
unboxed machine word. The specification operations stay on bit vectors for proofs:
`BF64.mul` reduces `carryLessMul` with `BF64.reduce`, and `powTwoPow`, `invItohTsujii` and
`BF64.npow` (binary exponentiation by `npowBinRec`) are built from it. Compiled code runs the
word kernel `BF64.Fast` instead. `Impl` declares `mul_eq_mulFast`,
`powTwoPow_eq_powTwoPowFast`, `invItohTsujii_eq_invFast` and `npow_eq_npowFast` as
`@[csimp]` lemmas, each before the first definition or instance that calls the operation.
The `Mul`, `Pow`, `Inv` and `Field` instances therefore call the kernel, and so does `Ext3`,
which multiplies and inverts through the base `Field` instance. Integer powers use
`zpowRec` over `BF64.npow`, so they run the binary kernel as well.

The kernel takes the low half of a carry-less product from `BinaryField.bmul64` and the high
half from `BinaryField.bmul64Hi` of the bit-reversed operands. `BF64.Fast.reduce` folds the
high word `hi` with `X^64 = X^4 + X^3 + X + 1`: it adds `foldLo hi`, the low 64 bits of
`hi * (X^4 + X^3 + X + 1)`, and then `foldLo (foldHi hi)`, where `foldHi hi` holds the four bits
that this product carries above bit 63. Squaring spreads each 32-bit half of the word with
`BinaryField.spread32` and reduces, without a multiplication. `BF64.Fast.inv` runs the
Itoh-Tsujii chain of `invItohTsujii` on words, and `BF64.Fast.npowGo` is binary
exponentiation from the low bit.

Addition stays one exclusive-or of the stored words. The IR walk in
[`../../tests/CompPolyTests/Fields/Binary/BF64/Routing/Check.lean`](../../tests/CompPolyTests/Fields/Binary/BF64/Routing/Check.lean)
fails if a product, square, inverse or power reached through these instances, through a
generic fold specialized at `BF64`, or through `Ext3` calls a specification operation. It
covers those definitions only, not every call site.

## Binary Tower Surface

The tower development splits into abstract theory, concrete constructions, and
support lemmas:

- `Tower/Abstract/*` - abstract tower definitions and algebra.
- `Tower/Concrete/*` - concrete basis, core definitions, and field instances.
  These modules use shared support lemmas without importing the abstract tower construction.
  `Tower/Equiv.lean` imports both constructions to relate them; use that bridge or
  `Tower/Impl.lean` when both presentations are needed.
  [Concrete/Algebra.lean](../../CompPoly/Fields/Binary/Tower/Concrete/Algebra.lean)
  identifies every ordered-level embedding with bitvector zero-extension. Embeddings preserve
  the stored natural word and the original bit position of each generator.
  [Concrete/Coordinates.lean](../../CompPoly/Fields/Binary/Tower/Concrete/Coordinates.lean)
  supplies `ConcreteBinaryTower.Coordinates.succCoordinates`: an
  executable linear equivalence from level `k + 1` to two level-`k` coefficients, ordered
  constant term first and generator term second. It uses the existing tower embedding
  for the scalar action. Pass it to `AlgebraTower.natCoordinatesOfLE` or
  `AlgebraTower.natCoordinatesConstOfLE` for coordinates between arbitrary ordered levels.
  [Concrete/CoordinateArithmetic.lean](../../CompPoly/Fields/Binary/Tower/Concrete/CoordinateArithmetic.lean)
  supplies the quadratic product, conjugate, norm, and total inverse formulas for these
  successor coordinates, including zero, without importing the abstract tower bridge.
  [Concrete/RelativeCoordinates.lean](../../CompPoly/Fields/Binary/Tower/Concrete/RelativeCoordinates.lean)
  specializes these maps as `coordinates` and `pack`, with round-trip and scalar-action laws.
  Its readback theorems identify each coefficient with the corresponding raw bit block,
  including natural-word and individual-bit readback. These coordinates use the tower field's
  own embedding and retain low-first block order.
  [Concrete/BasisCoordinates.lean](../../CompPoly/Fields/Binary/Tower/Concrete/BasisCoordinates.lean)
  identifies these executable coordinates with the representation of `multilinearBasis`
  at the same numeric indices. Its packing formula reconstructs a word as the sum of
  embedded coefficients times those basis vectors.
- `Tower/Support/*` - supporting lemmas about defining polynomials, linear
  independence, and finite-index helpers.
- `Tower/Fast.lean` - packed machine-word tower arithmetic with a GF(2^8)
  lookup-table base, proven against `ConcreteBTField`; `Field` instances and ring
  isomorphisms at every level up to GF(2^128). Runtime definitions live in the
  zero-import `Tower/FastDefs.lean` for `precompileModules` consumers.
- `Tower/Fast/Multilinear.lean` - opt-in refinement of eager packed product accumulation
  and coefficient-form multilinear evaluation to the concrete tower. It uses canonical
  `FastBT128` multiplication and addition with identity reduction; it does not provide
  an unreduced-product representation. `FastBT128.toNat_toConcrete` preserves the complete
  word across the field bridge. The `fields-tower-bt128-coeff-eval` benchmark group compares
  this consumer with concrete evaluation and participates in `--validate-only` checks.
- `Tower/Equiv.lean` and `Tower/Impl.lean` connect the layers and expose useful
  transport lemmas.
  The tower equivalence identifies the concrete and abstract multilinear basis vectors
  at the same numeric indices. The basis transport theorem uses the chosen tower scalar
  actions and changes coefficients by the base-level equivalence. Its representation theorem
  transfers coordinates at each numeric index, without repeating the basis-transport proof.
- `Tower/TensorAlgebra.lean` re-exports the generic tensor basis API from
  `CompPoly/LinearAlgebra/TensorProduct/Basis.lean`. Its right scalar action is
  explicit; importing either path preserves Mathlib's default left action. See
  [`../../CompPoly/LinearAlgebra/README.md`](../../CompPoly/LinearAlgebra/README.md)
  for the local algebra, module and scalar-action selection needed for equal tensor factors.

`Tower/Concrete/Arithmetic.lean` provides the nominal carrier, explicit word maps, named
multiplication/inversion/power routines, and elementary additive laws without the finite-field
certificate support. `Tower/Concrete/Core.lean` re-exports that interface and adds law records,
finite-field utilities and dictionary assembly. Canonical `Field` clients still import
`Tower/Concrete/Field.lean`, which supplies the recursive construction. The narrow arithmetic import
has a regression guard excluding the support chain and certificate/construction declarations.

The concrete tower's `Field` dictionary uses binary exponentiation for natural powers and
binary exponentiation followed by inversion for negative integer powers. The public
`npow_def` and `zpow_def` identify those operations; `concrete_pow_nat_eq_pow` relates the
named raw binary-power routine to natural field powers. Integer-power notation uses the
field dictionary. The old `instHPowConcreteBTFℤ` name remains as a deprecated explicit
dictionary, without an instance registration. The former standalone `HAdd`, `HMul`, and
`HDiv` dictionaries likewise remain only as deprecated explicit names; notation inherits the
homogeneous operations.

Use the tower subtree when the task is about characteristic-2 extensions more
generally, not just GHASH.

`ConcreteBTField.ofBitVec` and `ConcreteBTField.toBitVec` give explicit access to the
stored word; `ConcreteBTField.equivBitVec` packages their inverse laws.
`ConcreteBTField.toNat` reads the entire unsigned word, and `fromNat` constructs a
word by reducing modulo `2^(2^k)` at level `k`. These are representation maps,
not field homomorphisms. In particular, `fromNat (k := 1) 2` stores word `2`, while
the field numeral `(2 : ConcreteBTField 1)` is zero.

The endpoint embedding theorems state zero-extension after `toBitVec`, and the
relative-coordinate slice theorem constructs each field coefficient with
`ofBitVec`. Use `toBitVec_coordinates` for raw slices, `getLsbD_coordinates` for
individual bits, and `toNat_coordinates` for unsigned blocks. The nominal carrier rejects
implicit conversion to and from raw words or the distinct `BF64` presentation. In particular,
a tower type ascription on an inline `BitVec` literal is rejected; use `ofBitVec` or `fromNat`.
`ConcreteBTField.ext` proves equality from equal stored words. The available comparison
operations order the unsigned stored words, independently of field arithmetic.

The recursive field construction and the fast packed-word refinement remain in place.
The concrete additive NTT's `BTF₃` aliases retain their canonical arithmetic dictionaries and
a computable enumeration of the 256 byte-field elements; this does not supply executable
enumeration at larger tower levels.

## Additive NTT Surface

The additive-NTT stack is split by role rather than by one monolithic file:

- [`../../CompPoly/Fields/Binary/AdditiveNTT/Domain.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/Domain.lean)
  defines the evaluation domains.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/NovelPolynomialBasis.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/NovelPolynomialBasis.lean)
  develops the basis used by the algorithm.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/Intermediate.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/Intermediate.lean)
  holds the intermediate polynomial layer.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/Algorithm.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/Algorithm.lean)
  defines evaluation points, twiddle factors, stage updates, and the algorithm data
  flow.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/Executable.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/Executable.lean)
  defines the generic function-backed and array-backed algorithms without importing a tower
  construction.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/Impl.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/Impl.lean)
  re-exports those algorithms with concrete tower bases, instances, and the existing example.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/Correctness.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/Correctness.lean)
  proves the generic implementations correct without requiring a concrete tower. The umbrella
  `AdditiveNTT.lean` retains the combined generic and concrete surface for existing consumers.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/Coset.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/Coset.lean)
  proves the Lin-Chung-Han transform over any coset, and its inverse, from Mathlib alone.
  It indexes the basis by natural numbers and needs only a field of characteristic 2.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/CosetBridge.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/CosetBridge.lean)
  shows the coset objects agree with `W`, `normalizedW`, `Xⱼ`, and `additiveNTT`.
  Results proved in either presentation can be cited in the other.
- [`../../CompPoly/Fields/Binary/AdditiveNTT/MulX.lean`](../../CompPoly/Fields/Binary/AdditiveNTT/MulX.lean)
  defines multiplication by `X` on novel-basis coefficients via the characteristic-2 product
  rule (`normalized_sq_eq`), builds the truncated `2 ^ c × 2 ^ c` shift matrix
  (`novelBasisMulXMatrix`, dropping index `2 ^ c`), and proves `novelBasisMulX_eval` under
  `Independent β c` when the last coefficient vanishes.

When changing additive NTT, expect to read several of these files together.
Algorithm changes often cascade into `Intermediate`, `Impl`, and `Correctness`.

## Where To Start By Task

- Shared BitVec or characteristic-2 helper lemma: `Binary/Common.lean`
- GHASH field model or certificate proof: `Binary/BF128Ghash/`
- Polynomial-basis `GF(2^64)` or its quadratic or cubic extension: `Binary/BF64/`
- General tower-field structure or extension lemmas: `Binary/Tower/`
- Additive-NTT basis, domain, or correctness proof: `Binary/AdditiveNTT/`

## Reading Order Suggestions

- For GHASH: `Prelude` -> `Basic` -> `Impl`
- For the two-limb GHASH carrier: `Common/WordDefs` -> `Fast/Defs` -> `Common/CarryLessNat` ->
  `Common/Word` -> `Fast/Kernel` -> `Fast/Square` -> `Fast/Basic` -> `Fast/Bytes`
- For polynomial-basis `GF(2^64)`: `Basic` -> `Fast/Defs` -> `Fast/Kernel` -> `Reduce` ->
  `Impl` -> `Ext2` / `Ext3`
- For tower fields: `Prelude` / `Basic` -> `Abstract` or `Concrete` branch ->
  `Equiv` / `Impl`
- For additive NTT: `Domain` -> `NovelPolynomialBasis` -> `Intermediate` ->
  `Algorithm` -> `Executable` -> `Correctness`; add `Impl` for concrete tower instances
