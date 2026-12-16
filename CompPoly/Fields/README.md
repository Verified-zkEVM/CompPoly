# Fields for ZK Protocols

This directory contains formally verified field infrastructure used in zero-knowledge proof systems and elliptic-curve cryptography, including scalar prime fields and binary-field constructions.

## Modules

| Module | Description |
|--------|-------------|
| **Basic.lean** | `NonBinaryField` type class (char ≠ 2), polynomial composition lemmas (`coeffs_of_comp_minus_x`, `comp_x_square_coeff`). |
| **PrattCertificate.lean** | Lucas test for primality and Pratt certificate infrastructure (`PrattCertificate`, `PrattCertificate'`) for proving concrete primality goals. |
| **BabyBear.lean** | Facade for BabyBear modules, re-exporting the canonical field and fast native-word implementation. |
| **BabyBear/Basic.lean** | \(2^{31} - 2^{27} + 1\) — Risc Zero. |
| **BabyBear/Fast.lean** | BabyBear-namespaced API over the shared fast-field implementation (`Montgomery/Native32Field.lean`): thin wrappers forwarding the native `UInt32` Montgomery-residue operations and their `BabyBear.Field` equivalence (`@[simp]`) lemmas. |
| **BLS12_377.lean** | Facade for the BLS12-377 modules, re-exporting the canonical field and the fast four-limb implementation. |
| **BLS12_377/Basic.lean** | Scalar field of BLS12-377 (253-bit, 2-adicity 47) — Zexe. |
| **BLS12_377/Fast.lean** | Four-limb Montgomery instantiation of the BLS12-377 scalar field (`Mont64x4Field` and `GcdData` constants, `ScalarField`, `ringEquiv`). |
| **BLS12_381.lean** | Facade for the BLS12-381 modules, re-exporting the canonical field and the fast four-limb implementation. |
| **BLS12_381/Basic.lean** | Scalar field of BLS12-381 (255-bit, 2-adicity 32). |
| **BLS12_381/Fast.lean** | Four-limb Montgomery instantiation of the BLS12-381 scalar field (`Mont64x4Field` and `GcdData` constants, `ScalarField`, `ringEquiv`). |
| **BN254.lean** | Facade for the BN254 modules, re-exporting the canonical field and the fast four-limb implementation. |
| **BN254/Basic.lean** | Scalar field of BN254 (254-bit, 2-adicity 28). |
| **BN254/Fast.lean** | Four-limb Montgomery instantiation of the BN254 scalar field (`Mont64x4Field` and `GcdData` constants, `ScalarField`, `ringEquiv`). |
| **Extension.lean** | Facade for the field-extension stack (arbitrary monic modulus; binomial as a special case). |
| **Extension/Binomial.lean** | Irreducibility of `X^d - W` over a finite field: Rabin's test collapsed to two base-field exponentiations (`irreducible_X_pow_four_sub_C_iff`). |
| **Extension/Arithmetic.lean** | `ExtensionParams` (degree, lower coefficients of the monic modulus, base cardinality), `BinomialParams` and its `toExtensionParams`, and the presentation-indexed carrier `Ext P` with length-`d` coefficient vectors and ring operations — including the `red` reduction table and the `@[csimp]`-registered `mulTbl`. |
| **Extension/Defs.lean** | Polynomial specifications, degree/monicity, and binomial correspondence. |
| **Extension/Cardinality.lean** | Proof-only finiteness, optional enumeration, and certified cardinality of the coefficient carrier. |
| **Extension/Bridge.lean** | `toQuot : Ext P → AdjoinRoot P.poly`, its ring-hom and injectivity proofs, and `CommRing (Ext P)`. |
| **Extension/Field.lean** | Bijectivity (`ringEquivQuot`), cardinality, Fermat inversion, and `Field (Ext P)`. |
| **Extension/Map.lean** | Base change `ExtensionParams.map` along a ring homomorphism, and transfer of irreducibility along a ring isomorphism (`irreducible_map_ringEquiv`). |
| **BabyBear/Ext4.lean** | \(\mathrm{BabyBear}[X]/(X^4 - 11)\). |
| **BabyBear/FastExt4.lean** | The `Binomial4` instance `X^4 - 11` over the fast BabyBear carrier and `BabyBear.Fast.Ext4`; irreducibility transferred from `BabyBear/Ext4.lean`. |
| **BabyBear/InterpolateCoset.lean** | The compiled `PackedInterpolation` instance for BabyBear. |
| **KoalaBear/Ext4.lean** | \(\mathrm{KoalaBear}[X]/(X^4 - 3)\). |
| **KoalaBear/FastExt4.lean** | The `Binomial4` instance `X^4 - 3` over the fast KoalaBear carrier, with `mulW x = x + x + x`, and `KoalaBear.Fast.Ext4`; irreducibility transferred from `KoalaBear/Ext4.lean`. |
| **KoalaBear/InterpolateCoset.lean** | The compiled `PackedInterpolation` instance for KoalaBear. |
| **KoalaBear/Ext5.lean** | \(\mathrm{KoalaBear}[X]/(X^5 + X^2 - 1)\) — first non-binomial modulus; no degree-5 binomial exists since \(\gcd(5, p-1) = 1\). |
| **KoalaBear/Ext5/QuinticCertData.lean** | Generated Rabin certificate data for the quintic. Regenerate with `scripts/gen_rabin_certificate.py`; do not hand-edit. |
| **KoalaBear/Ext5/QuinticIrreducible.lean** | Kernel-checked irreducibility of \(X^5 + X^2 - 1\) via Rabin's test at prime degree. |
| **KoalaBear/Ext6.lean** | \(\mathrm{KoalaBear}[X]/(X^6 + X^3 + 1)\) — \(\Phi_9\), a \(2^{186}\)-element field. No degree-6 binomial exists since \(3 \nmid p-1\) makes every element a cube. |
| **KoalaBear/Ext6/SexticCertData.lean** | Generated Rabin certificate data for the sextic, including one coprimality certificate per prime factor of 6. Do not hand-edit. |
| **KoalaBear/Ext6/SexticIrreducible.lean** | Kernel-checked irreducibility of \(X^6 + X^3 + 1\) via Rabin's test at composite degree. |
| **KoalaBear/Ext6/GaloisField.lean** | Opt-in bridge identifying `Ext6` with Mathlib's abstract `GaloisField KoalaBear.fieldSize 6` (ArkLib's `KoalaSextic` parameter point). Separate module so the GaloisField import is not forced on `Ext6` users. |
| **Goldilocks.lean** | Facade for the \(2^{64} - 2^{32} + 1\) Plonky2/3 field, re-exporting the canonical `ZMod` model and fast native-word implementation. |
| **Goldilocks/Basic.lean** | Canonical \(2^{64} - 2^{32} + 1\) field model and primality proof. |
| **Goldilocks/Fast.lean** | Verified `UInt64` Goldilocks field over the `FastDefs` kernels, bespoke since a one-word 64-bit prime fits neither Montgomery carrier. |
| **Goldilocks/FastDefs.lean** | Zero-import runtime word kernels for Goldilocks, so `precompileModules` lanes can compile them. |
| **Goldilocks/FastReduction.lean** | Bounds and canonical-field cast lemmas for the `FastDefs` kernels. |
| **Hachi.lean** | \(2^{32} - 99\) — 32-bit prime field. **Name provisional.** Included as a 32-bit example rather than a production target: it exercises a base field with no Montgomery fast path (`Mont32Field` requires modulus < 2^31) and two-adicity 2, so no radix-2 NTT domain exists for it. |
| **Hachi/Ext4.lean** | \(\mathrm{Hachi}[X]/(X^4 - 2)\). |
| **KoalaBear.lean** | Facade for KoalaBear modules, re-exporting the canonical field and fast native-word implementation. |
| **KoalaBear/Basic.lean** | \(2^{31} - 2^{24} + 1\) — lean Ethereum spec. |
| **KoalaBear/Fast.lean** | KoalaBear-namespaced API over the shared fast-field implementation (`Montgomery/Native32Field.lean`): thin wrappers forwarding the native `UInt32` Montgomery-residue operations and their `KoalaBear.Field` equivalence (`@[simp]`) lemmas. |
| **Mersenne31.lean** | Facade for the \(2^{31} - 1\) Circle STARK field, re-exporting the canonical `ZMod` model, fast native-word implementation, and circle group/domain indexing API. |
| **Mersenne31/Basic.lean** | Canonical \(2^{31} - 1\) field model and primality proof. |
| **Mersenne31/Fast.lean** | Verified `UInt32` implementation of Mersenne31 arithmetic. |
| **Mersenne31/Circle.lean** | Additive circle group with fast scalars, proved generator order and index homomorphism, and bounded subgroup indices. The canonical domain enumerates every full-coset point exactly once. See the [circle-group guide](../../docs/wiki/field-extensions.md#mersenne31-circle-group). |
| **Mersenne31/CircleFold.lean** | Projected M31 line domain and the unnormalized circle-to-line fold with its evaluation identity. See the [circle-to-line fold guide](../../docs/wiki/field-extensions.md#circle-to-line-fold). |
| **Mersenne31/LineFold.lean** | Canonical line-to-line fold, opposite-coordinate pairing, and the evaluation identity on the smaller domain. See the [line-to-line fold guide](../../docs/wiki/field-extensions.md#folding-the-projected-line). |
| **Montgomery/Basic.lean** | Radix-generic Montgomery reduction, field-agnostic number theory shared by the fast prime fields. |
| **Montgomery/DivstepDefs.lean** | Zero-import word-sized divstep loop (`gcdInner`, and `gcdInnerFast` on signed-word coefficients for the checked candidate) and bit-length helper of the binary-GCD inversion, kept apart from the four-limb runtime because they act on single words. |
| **Montgomery/Divstep.lean** | Unfolding lemmas for `gcdInner`, the divstep coefficient bound (`gcdInner_natAbs_le_31`), and signed-word agreement (`gcdInnerWord_eq_gcdInner`, `gcdInnerFast_eq_gcdInner`, `gcdInnerFast_eq_gcdInner_31`). |
| **Montgomery/Native32.lean** | Raw `UInt32`/`UInt64` Montgomery reduction over explicit word constants, including bounds and correctness. |
| **Montgomery/Native32Field.lean** | Per-field parameters, the shared `FastField` carrier, arithmetic, instances, and canonical-field bridge. |
| **Montgomery/Native32Ext4.lean** | The fast quartic binomial extension `Ext4 p` over any `Mont32Field p` with a `Binomial4 p` instance: one-reduction multiplication, norm-based inversion, `specEquiv` with the spec field `Ext4.Spec p` over `FastField p`, and the byte codec. |
| **Montgomery/InterpolateCoset.lean** | Plonky3's `interpolate_coset` over `FastField p` and `Ext4 p`: barycentric evaluation from coset values at an extension point, proved equal to `aeval`. |
| **Montgomery/InterpolateCosetPacked.lean** | The packed-word implementation: base-field weights in blocks, lazy column sums, parallel row ranges; dispatched through the class `PackedInterpolation p`. |
| **Montgomery/InterpolateCosetPackedCorrectness.lean** | `interpolateCosetPacked_eq`: the packed implementation equals the reference off the coset. |
| **Montgomery/Native64x4Defs.lean** | Zero-import runtime definitions of the four-limb (64-bit-radix) Montgomery arithmetic, for `precompileModules` consumers. |
| **Montgomery/Native64x4.lean** | Word-level specifications and add/sub/negate correctness for the four-limb arithmetic. |
| **Montgomery/Native64x4Mul.lean** | Correctness of the four-limb CIOS Montgomery multiplication. |
| **Montgomery/Native64x4Field.lean** | The `Mont64x4Field` class, `FastField` carrier, arithmetic, instances, and canonical-field bridge for any prime modulus below `2^256`. |
| **Montgomery/Native64x4Bytes.lean** | Byte codec of the four-limb carrier, agreeing with the `ZMod` codec. |
| **Montgomery/Native64x4InvDefs.lean** | Mathlib-free binary-GCD inversion runtime ([eprint 2020/972](https://eprint.iacr.org/2020/972)) over four limbs: the `GcdData` schedule, the candidate, and the checked `invGcdRaw`. |
| **Montgomery/Native64x4Inv.lean** | Correctness of the checked four-limb inversion (`invGcdRaw`, wrapper `FastField.invGcd`), the candidate's mac-width safety, and signed-word divstep agreement for the main loop, final chunks, and candidate (`gcdInvCandidate_gcdInnerFast`). |
| **Pasta.lean** | Facade for the Pasta modules, re-exporting the canonical Pallas/Vesta base fields and their fast native-word implementations. |
| **Pasta/Basic.lean** | The two 255-bit Pasta base primes (Pallas base = Vesta scalar and vice versa), with Pratt primality certificates. |
| **Pasta/Fast.lean** | Pallas- and Vesta-namespaced API over the shared four-limb fast-field implementation, with per-field constants and canonical-field bridges. |
| **Secp256k1.lean** | Facade for the Secp256k1 modules, re-exporting the canonical base and scalar fields and their fast four-limb implementations. |
| **Secp256k1/Basic.lean** | Base and scalar fields for the Secp256k1 curve (used in Bitcoin/Ethereum), with Pratt primality certificates. |
| **Secp256k1/Fast.lean** | Four-limb Montgomery instantiation of both Secp256k1 fields (`Mont64x4Field` and `GcdData` constants, `ScalarField`, `BaseField`, ring equivalences). |

## Binary-field modules

The `Binary/` subtree provides characteristic-2 field infrastructure used by GHASH and additive-NTT workflows:

- `Binary/Aes/*` — the degree-eight AES polynomial field, reusing `Ext` arithmetic with explicit
  `BitVec 8` coordinates and a separate kernel-checked irreducibility certificate.
- `Binary/Aes/Ghash.lean` — the executable, certified embedding at the selected GHASH root.
- `Binary/BF128Ghash/*` — GF(2^128) model, a nominal polynomial-basis carrier stored in two `UInt64` limbs with explicit `BitVec 128` coordinates, and certificates for the GHASH modulus.
- `Binary/BF64/*` — polynomial-basis GF(2^64) (`GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`) with a nominal carrier storing a `UInt64` word of polynomial-basis coordinates, whose compiled arithmetic runs on the word kernel `BF64.Fast`, plus its degree-2 extension GF(2^128) (leanVM's field `E`) and its degree-3 extension GF(2^192). A different basis from the GF(2^64) rung of `Binary/Tower/`, so the two disagree on bit-level encodings.
- `Binary/AdditiveNTT/*` — additive-NTT domain/algorithm/correctness stack.
- `Binary/Tower/*` — abstract/concrete binary tower-field constructions and supporting lemmas.
- `Binary/Tower/Fast.lean` — packed machine-word tower arithmetic with a GF(2^8) table base, proven against the concrete tower; `Field` instances up to GF(2^128).
- `Binary/Tower/FastDefs.lean` — zero-import runtime definitions of the packed tower arithmetic, for `precompileModules` consumers.

## Field extensions

`Extension/` provides computable `F[X]/f` arithmetic for an arbitrary monic `f` over any finite
base field, with the `Field` structure proved against `AdjoinRoot f`, plus
`Algebra F (Ext P)`, a base embedding `ofBase`, and the adjoined root `gen`. Binomial moduli
`X^d - W` are the special case entered through `BinomialParams.toExtensionParams`, and get
`gen ^ d = ofBase W`. At degree two, compiled code multiplies by Karatsuba and inverts through
the norm (`Extension/Quadratic.lean`). Nothing assumes odd characteristic: `Binary/BF64/Ext2.lean` and
`Binary/BF64/Ext3.lean` instantiate the framework over `GF(2^64)`, though the
odd-characteristic instances are still the
better-exercised path.

Irreducibility of the defining polynomial comes from Rabin's test. For a binomial it collapses to
two exponentiations in the base field — no generated certificates. For a general modulus it uses
kernel-checked certificates emitted by `scripts/gen_rabin_certificate.py`, with one coprimality
certificate per prime factor of the degree. Neither path uses `native_decide`. See
[`../../docs/wiki/field-extensions.md`](../../docs/wiki/field-extensions.md).

The characteristic-2 `Binary/Tower/` stack is a separate, independent development.

## Primality proofs

Primality is proved via Pratt certificates (Lucas witnesses). Some field definitions (e.g. BN254, BLS12_377) use explicit `PrattCertificate'` proofs, while others construct certificate-driven primality proofs in a similar style.

## References

- [Kestrel crypto primes (ACL2)](https://github.com/acl2/acl2/tree/master/books/kestrel/crypto/primes)
- [SEC 2.4.1 — Secp256k1](http://www.secg.org/sec2-v2.pdf)
- [BCGMMW18 — Zexe (BLS12-377)](https://eprint.iacr.org/2018/962)
- [Rabin80 — Probabilistic Algorithms in Finite Fields](https://doi.org/10.1137/0209024)
- [Lidl & Niederreiter — Finite Fields, 2nd ed., Theorem 3.75](https://doi.org/10.1017/CBO9780511525926)
