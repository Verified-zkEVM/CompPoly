/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/
module

public import CompPoly.Fields.Binary.BF128Ghash.Prelude
import CompPoly.Data.Polynomial.RabinCertificateBinarySparse

/-!
# BinaryField128Ghash

Define `GF(2^128)` as a single field extension over `GF(2)` using the GHASH polynomial
from AES-GCM: `P(X) = X^128 + X^7 + X^2 + X + 1`.

## Main Definitions

- `ghashPoly`: The defining polynomial `X^128 + X^7 + X^2 + X + 1` over `GF(2)`
- `BF128Ghash`: The field `GF(2^128)` defined as `GF(2)[X]/(ghashPoly)`
- `ghashPoly_irreducible`: The irreducibility of the GHASH polynomial

## Proof Strategy (Rabin's Irreducibility Test)

For a polynomial `P` of degree `n` over `GF(q)`, `P` is irreducible iff:
1. `P` divides `X^(q^n) - X`
2. `EuclideanDomain.gcd(P, X^(q^(n/l)) - X) = 1` for all prime factors `l` of `n`.

For GHASH (`n=128`, `q=2`), the only prime factor of `128` is `2`.
Thus, we only need to check:
1. `P | (X^(2^128) + X)`   (Note: `-X = +X` in `GF(2)`)
2. `EuclideanDomain.gcd(P, X^(2^64) + X) = 1`

`ghashPoly_irreducible` discharges both conditions with one kernel evaluation of
`CompPoly.RabinCert.BinarySparse.check`
(`CompPoly/Data/Polynomial/RabinCertificateBinarySparse.lean`), with `ghashPoly` written as
`modulus 128 [0, 1, 2, 7]` and one cofactor for `X^(2^64) + X`.

## References
* [NIST-SP-800-38D] Dworkin, M. Recommendation for Block Cipher Modes of Operation:
  Galois/Counter Mode (GCM) and GMAC. NIST Special Publication 800-38D.
  https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf

* [Rabin80] Michael O. Rabin. Probabilistic Algorithms in Finite Fields.
  SIAM Journal on Computing, 9(2):273-280, 1980. https://doi.org/10.1137/0209024

-/

@[expose] public section

namespace BF128Ghash
open Polynomial AdjoinRoot
noncomputable section

set_option maxRecDepth 1000

/-- `ghashPoly` is irreducible. It is `modulus 128 [0, 1, 2, 7]`, and the kernel evaluates the
Boolean `CompPoly.RabinCert.BinarySparse.check` with the single cofactor for `128 / 2 = 64`, which
`scripts/gen_rabin_certificate_binary_sparse.py 128 0 1 2 7` produces. -/
theorem ghashPoly_irreducible : Irreducible ghashPoly := by
  have h : ghashPoly = CompPoly.RabinCert.BinarySparse.modulus 128 [0, 1, 2, 7] := by
    simp only [ghashPoly, CompPoly.RabinCert.BinarySparse.modulus, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, pow_zero, pow_one, add_zero]
    ring
  rw [h]
  exact CompPoly.RabinCert.BinarySparse.irreducible_of_check
    (certs := [(64, 0x9e4af928ddbc838a41a8cafd2c95b018)]) (by decide +kernel)

-- Register the Fact instance so other files can use it automatically
instance : Fact (Irreducible ghashPoly) := ⟨ghashPoly_irreducible⟩

set_option linter.dupNamespace false in
/-- GF(2^128) as the quotient field GF(2)[X]/(P(X)) where P is the GHASH polynomial. -/
abbrev BF128Ghash : Type := AdjoinRoot ghashPoly

/-- BF128Ghash is a field. -/
instance instFieldBF128Ghash : Field BF128Ghash := AdjoinRoot.instField

/-- BF128Ghash is a commutative ring. -/
instance instCommRingBF128Ghash : CommRing BF128Ghash := inferInstance

/-- BF128Ghash is nontrivial. -/
instance instNontrivialBF128Ghash : Nontrivial BF128Ghash := inferInstance

/-- BF128Ghash is inhabited. -/
instance : Inhabited BF128Ghash := ⟨0⟩

/-- BF128Ghash is an algebra over GF(2). -/
instance : Algebra (ZMod 2) BF128Ghash := AdjoinRoot.instAlgebra ghashPoly

/-- BF128Ghash has characteristic 2. -/
instance : CharP BF128Ghash 2 := by
  have : CharP (ZMod 2) 2 := inferInstance
  apply charP_of_injective_algebraMap' (ZMod 2) 2

/-- The canonical embedding of GF(2) into BF128Ghash. -/
def ofGF2 : ZMod 2 →+* BF128Ghash := algebraMap (ZMod 2) BF128Ghash

/-- The generator of the field (root of the GHASH polynomial). -/
def root : BF128Ghash := AdjoinRoot.root ghashPoly

/-- The root satisfies the GHASH polynomial equation:
    root^128 + root^7 + root^2 + root + 1 = 0 -/
theorem root_satisfies_poly : root^128 + root^7 + root^2 + root + 1 = 0 := by
  calc
    _ = (AdjoinRoot.mk ghashPoly X)^128 + (AdjoinRoot.mk ghashPoly X)^7 +
        (AdjoinRoot.mk ghashPoly X)^2 + AdjoinRoot.mk ghashPoly X + 1 := by
      simp only [root, AdjoinRoot.mk_X]
    _ = AdjoinRoot.mk ghashPoly (X^128 + X^7 + X^2 + X + 1) := by
      rw [map_add, map_add, map_add, map_add, map_pow, map_pow, map_pow, map_one]
    _ = 0 := by
      change AdjoinRoot.mk ghashPoly ghashPoly = 0
      exact AdjoinRoot.mk_self

/-- BF128Ghash is a finite type. -/
instance : Fintype BF128Ghash := by
  have h_ghashPoly_ne_zero : ghashPoly ≠ 0 := Irreducible.ne_zero ghashPoly_irreducible
  let pb := AdjoinRoot.powerBasis h_ghashPoly_ne_zero
  letI : Module.Finite (ZMod 2) BF128Ghash := PowerBasis.finite pb
  haveI : Finite BF128Ghash := by
    have : Module.finrank (ZMod 2) BF128Ghash = pb.dim := PowerBasis.finrank pb
    exact Finite.of_equiv (Fin pb.dim →₀ ZMod 2) (pb.basis.repr.toEquiv.symm)
  exact Fintype.ofFinite BF128Ghash

set_option maxRecDepth 3000 in
/-- The cardinality of BF128Ghash is 2^128. -/
theorem BF128Ghash_card : Fintype.card BF128Ghash = 2^128 := by
  -- Use the fact that AdjoinRoot of an irreducible polynomial of degree d
  -- over a field of size q has cardinality q^d
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := BF128Ghash)]
  -- The finrank is equal to the degree of the polynomial
  have h_ghashPoly_ne_zero : ghashPoly ≠ 0 := Irreducible.ne_zero ghashPoly_irreducible
  let pb := AdjoinRoot.powerBasis h_ghashPoly_ne_zero
  rw [PowerBasis.finrank pb]
  -- pb.dim = ghashPoly.natDegree by definition of AdjoinRoot.powerBasis
  -- We need to show pb.dim = 128
  have h_pb_dim : pb.dim = ghashPoly.natDegree := by
    -- This follows from the definition of AdjoinRoot.powerBasis
    rfl
  rw [h_pb_dim, ghashPoly_natDegree]
  -- Fintype.card (ZMod 2) = 2
  norm_num

end
end BF128Ghash
