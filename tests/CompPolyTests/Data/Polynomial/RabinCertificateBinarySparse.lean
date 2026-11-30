/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ozdemir
-/
module

public import CompPoly.Data.Polynomial.RabinCertificateBinarySparse

/-!
# Sparse binary Rabin-certificate tests

Tests of `CompPoly/Data/Polynomial/RabinCertificateBinarySparse.lean`. The kernel evaluates each
`check` with `decide +kernel`, and `irreducible_of_check` turns each success into an
irreducibility theorem. The cofactors come from `scripts/gen_rabin_certificate_binary_sparse.py`.

The accepted moduli are `192 [0, 1, 2, 7]`, `256 [0, 2, 5, 10]`, `571 [0, 2, 5, 10]` (a prime
degree), and `768 [0, 4, 17, 19]`. The rejected cases are a tampered cofactor, a missing
cofactor, a reducible modulus, a modulus with `2 * e > n`, and moduli of degree `0` and `1`.

The reducible modulus `X^8 + X^4 + X^2 + X + 1` is the product of two irreducible quartics. It
passes the Frobenius condition, so only the coprimality check can reject it.

The two moduli of degree `0`, `modulus 0 [] = 1` and `modulus 0 [0] = 0`, are not irreducible,
and only the condition `2 ≤ n` rejects them. Zero squarings leave the bitmask `2` of `X`
unchanged, and `0` has no prime divisors, so every other condition of `check` holds. These two
tests fail if that condition is dropped.

The tests with `2 * e > n` and with degree `1` do not isolate their parameter condition, because
the Frobenius condition fails for them as well.
-/

@[expose] public section

namespace CompPolyTests.RabinCertificateBinarySparse

open CompPoly.RabinCert.BinarySparse

/-! ### Accepted moduli -/

def certs192 : List (ℕ × ℕ) := [
  (96, 0x4d7b1a4abdd7016c3a22a6f8086819e103fc6cc72d1f1899),
  (64, 0x5d250df09cbe238d7b77315252dcc7f4b466c3ca9cbd85b7),
]

theorem check_192 : check 192 [0, 1, 2, 7] certs192 = true := by decide +kernel

theorem irreducible_192 : Irreducible (modulus 192 [0, 1, 2, 7]) :=
  irreducible_of_check check_192

def certs256 : List (ℕ × ℕ) := [
  (128, 0x41d07da235f08b92d026035887191e2fd91148129c622b9bd3caaa61ed5af509),
]

theorem check_256 : check 256 [0, 2, 5, 10] certs256 = true := by decide +kernel

theorem irreducible_256 : Irreducible (modulus 256 [0, 2, 5, 10]) :=
  irreducible_of_check check_256

def certs571 : List (ℕ × ℕ) := [
  (1,
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0e +
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff <<< 256 +
    0x00000000000000000000000000000000000000000000000003ffffffffffffff <<< 512),
]

theorem check_571 : check 571 [0, 2, 5, 10] certs571 = true := by decide +kernel

theorem irreducible_571 : Irreducible (modulus 571 [0, 2, 5, 10]) :=
  irreducible_of_check check_571

def certs768 : List (ℕ × ℕ) := [
  (384,
    0x837b818885d2840748960c95449adec78cb8cc4441d65f2e8bc0342c34aa7a09 +
    0x0c0b4fc98c68dfce7858fe266b3b9e9b19a04468596d9bc427f9e146d9120377 <<< 256 +
    0xa1aba99212d25eb22f62d3281c69128c731d5e0b6e00ff6fe029884567ea067f <<< 512),
  (256,
    0xf5dd63c9b743ffaef62fb30f1370f4820c39f4fd1eaa8d34301c68d8c13dfabe +
    0x7513e8d4eb8c7a4ce1bfd781b19efd6b3c92f2070066351868319d29b3bef0d8 <<< 256 +
    0xb1c1db5152497d51261798551f7e9e062d33a7ed8e4c3f3fabab574ba10e1677 <<< 512),
]

theorem check_768 : check 768 [0, 4, 17, 19] certs768 = true := by decide +kernel

theorem irreducible_768 : Irreducible (modulus 768 [0, 4, 17, 19]) :=
  irreducible_of_check check_768

/-- A field built on the modulus also needs its degree and monicity. `decide` discharges the
hypothesis that every exponent is below the degree. -/
example : (modulus 768 [0, 4, 17, 19]).natDegree = 768 ∧ (modulus 768 [0, 4, 17, 19]).Monic :=
  ⟨natDegree_modulus (by decide), monic_modulus (by decide)⟩

/-- The AES polynomial `X^8 + X^4 + X^3 + X + 1`, the smallest case with `2 * e = n`. -/
def certsAes : List (ℕ × ℕ) := [(4, 0x51)]

theorem check_aes : check 8 [0, 1, 3, 4] certsAes = true := by decide +kernel

/-! ### Rejected inputs -/

/-- Flipping one bit of the cofactor for `96` breaks `c * (X^(2^96) + X) = 1`. -/
theorem tampered_cofactor_rejected :
    check 192 [0, 1, 2, 7] (certs192.map fun (m, c) => (m, if m = 96 then c ^^^ 1 else c)) =
      false := by
  decide +kernel

/-- The prime `3` divides `192`, so the cofactor for `192 / 3 = 64` is required. -/
theorem missing_cofactor_rejected :
    check 192 [0, 1, 2, 7] (certs192.filter fun (m, _) => m != 64) = false := by
  decide +kernel

/-- No cofactor can make a reducible modulus pass. -/
theorem reducible_modulus_rejected :
    ∀ c < 256, check 8 [0, 1, 2, 4] [(4, c)] = false := by
  decide +kernel

/-- The modulus `X^8 + X^5 + X^3 + X + 1` is irreducible and `234` is its cofactor for `4`, but
`2 * 5 > 8` is outside the limits of `check`. For this modulus two reductions do not bring a
square below degree `8`, so the Frobenius condition fails as well. -/
theorem large_exponent_rejected : check 8 [0, 1, 3, 5] [(4, 234)] = false := by
  decide +kernel

/-- `modulus 0 [] = 1` is a unit. Only the condition `2 ≤ n` rejects it. -/
theorem unit_modulus_rejected : check 0 [] [] = false := by decide +kernel

/-- `modulus 0 [0] = X ^ 0 + X ^ 0 = 0`. Only the condition `2 ≤ n` rejects it. -/
theorem zero_modulus_rejected : check 0 [0] [] = false := by decide +kernel

/-- `check` rejects the irreducible `X + 1`, because degree `1` is outside its limits. The
Frobenius condition fails as well: squaring modulo `X + 1` returns values below `2`, so the
result never equals the bitmask `2` of `X`. -/
theorem degree_one_rejected : check 1 [0] [] = false := by decide +kernel

end CompPolyTests.RabinCertificateBinarySparse
