/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public meta import CompPoly.Univariate.EvalFastFields

/-!
# Parallel one-point evaluation tests

Executable checks of `CPolynomial.evalFast` against `evalHorner` and `eval`. The cases cover the
empty and constant polynomials, sizes just below, at and above twice `EvalKernel.minLeaf` (the
first split), and `logWorkers` values 0, 1 and 8. They run the generic kernel over `ℕ` and the
specification field `KoalaBear.Field`, and the lazy kernels of
`CompPoly.Univariate.EvalFastFields` for Goldilocks, KoalaBear and the BN254 scalar field.
-/

public meta section

namespace CompPoly.CPolynomial.EvalFastTests

/-- Trim a coefficient array into a canonical polynomial. -/
def poly {R : Type*} [Zero R] [BEq R] [LawfulBEq R] (coeffs : Array R) : CPolynomial R :=
  let p : CPolynomial.Raw R := coeffs
  ⟨p.trim, Raw.Trim.isCanonical_trim p⟩

/-- `n` coefficients just below `modulus`, so that lazy accumulators come near their bounds. -/
def coeffs {R : Type*} [NatCast R] (modulus n : Nat) : Array R :=
  Array.ofFn fun i : Fin n ↦ ((modulus - 1 - (i.val * 2654435761) % modulus : Nat) : R)

/-- A polynomial of exactly `n` coefficients from `coeffs`, with leading coefficient 1. -/
def polyOfSize {R : Type*} [Semiring R] [BEq R] [LawfulBEq R] (modulus n : Nat) :
    CPolynomial R :=
  poly ((coeffs (R := R) modulus (n - 1)).push 1)

/-- `evalFast` agrees with `evalHorner` at every point and for every `logWorkers`. -/
def agrees {R : Type*} [Semiring R] [CPolynomial.EvalKernel R] [BEq R] (p : CPolynomial R)
    (points : List R) (logWorkers : List Nat := [0, 1, 8]) : Bool :=
  points.all fun x ↦
    let expected := p.evalHorner x
    evalFast x p == expected && logWorkers.all fun d ↦ evalFast x p d == expected

/-- `agrees`, and also agreement with the sum-of-powers `eval`; for small polynomials. -/
def agreesEval {R : Type*} [Semiring R] [CPolynomial.EvalKernel R] [BEq R] (p : CPolynomial R)
    (points : List R) : Bool :=
  agrees p points && points.all fun x ↦ p.evalHorner x == p.eval x

/-- Empty, constant and small polynomials, and sizes `2 * minLeaf - 1`, `2 * minLeaf` and
`2 * minLeaf + 1`, each of exactly that many coefficients. -/
def suite {R : Type*} [Semiring R] [CPolynomial.EvalKernel R] [BEq R] [LawfulBEq R]
    (modulus : Nat) (small large : List R) : Bool :=
  let leaf := CPolynomial.EvalKernel.minLeaf (R := R)
  agreesEval (poly (#[] : Array R)) small &&
  small.all (fun x ↦ evalFast x (poly (#[] : Array R)) == 0) &&
  agreesEval (poly #[((modulus - 1 : Nat) : R)]) small &&
  agreesEval (polyOfSize (R := R) modulus 37) small &&
  [2 * leaf - 1, 2 * leaf, 2 * leaf + 1].all fun n ↦
    let p := polyOfSize (R := R) modulus n
    p.val.size == n && agrees p large

-- The generic kernel over `ℕ`; the values grow, so the coefficients stay small.
#guard suite (R := ℕ) 1000 [0, 1, 3] [3]

-- The generic kernel over the KoalaBear specification field `ZMod p`.
#guard suite (R := KoalaBear.Field) KoalaBear.fieldSize
  [0, 1, (KoalaBear.fieldSize - 1 : ℕ)] [(KoalaBear.fieldSize - 2 : ℕ)]

-- Goldilocks: an arbitrary 64-bit accumulator.
#guard CPolynomial.EvalKernel.minLeaf (R := Goldilocks.Fast.Field) == 8192
#guard suite (R := Goldilocks.Fast.Field) Goldilocks.fieldSize
  [0, 1, (Goldilocks.fieldSize - 1 : ℕ)] [(Goldilocks.fieldSize - 2 : ℕ)]

-- KoalaBear: a Montgomery residue below `2p`.
#guard CPolynomial.EvalKernel.minLeaf (R := KoalaBear.Fast.Field) == 8192
#guard suite (R := KoalaBear.Fast.Field) KoalaBear.fieldSize
  [0, 1, (KoalaBear.fieldSize - 1 : ℕ)] [(KoalaBear.fieldSize - 2 : ℕ)]

-- BN254: four limbs below `3p`, and a smaller `minLeaf`.
#guard CPolynomial.EvalKernel.minLeaf (R := BN254.Fast.ScalarField) == 1024
#guard suite (R := BN254.Fast.ScalarField) BN254.scalarFieldSize
  [0, 1, (BN254.scalarFieldSize - 1 : ℕ)] [(BN254.scalarFieldSize - 2 : ℕ)]

-- BN254 with three levels of uneven splits: 8195 coefficients, `logWorkers` up to 8.
#guard agrees (polyOfSize (R := BN254.Fast.ScalarField) BN254.scalarFieldSize (8 * 1024 + 3))
  [(BN254.scalarFieldSize - 2 : ℕ)] [2, 3, 8]

end CompPoly.CPolynomial.EvalFastTests
