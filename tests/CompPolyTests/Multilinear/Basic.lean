/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Piotr Paradzinski
-/
module

import CompPoly.Multilinear.Basic

/-!
# Multilinear polynomial tests

Regression tests for rewriting with Mathlib's additive and scalar-multiplication laws.

`CMlPolynomial R n` and `CMlPolynomialEval R n` are reducible aliases of `Vector R (2 ^ n)`. So
`+`, `0` and `•` on them elaborate to core's componentwise `Vector` instances, while Mathlib's
lemmas and maps produce terms over the `AddCommMonoid` and `Module` instances. Each test below
fails unless the two agree at instance transparency.
-/

open CompPoly

section CMlPolynomial

variable {R : Type} [CommRing R] {n : ℕ} (p q : CMlPolynomial R n) (r s : R) (k : ℕ)

example : 0 + p = p := by
  rw [zero_add]

example : p + q = q + p := by
  rw [add_comm]

-- `map_add` needs an `AddHomClass` instance for the `+` that elaboration picks, which is core's.
-- It finds one only if the `AddCommMonoid` instance's `+` agrees with core's.
example (f : R →+ CMlPolynomial R n) (a b : R) (i : ℕ) (h : i < 2 ^ n) :
    (f (a + b))[i] = (f a)[i] + (f b)[i] := by
  rw [map_add, Vector.getElem_add]

example : r • (p + q) = r • p + r • q := by
  rw [smul_add]

example : r • (0 : CMlPolynomial R n) = 0 := by
  rw [smul_zero]

example : (0 : R) • p = 0 := by
  rw [zero_smul]

example : (r + s) • p = r • p + s • p := by
  rw [add_smul]

example : (1 : R) • p = p := by
  rw [one_smul]

example : (r * s) • p = r • s • p := by
  rw [mul_smul]

-- `k • p` elaborates through the `AddCommMonoid` instance's `nsmul`.
example (i : ℕ) (h : i < 2 ^ n) : (k • p)[i] = k • p[i] := by
  rw [Vector.getElem_smul]

-- `map_smul` likewise needs the `Module` instance's `•` to agree with core's.
example (f : R →ₗ[R] CMlPolynomial R n) (a : R) (i : ℕ) (h : i < 2 ^ n) :
    (f (r • a))[i] = r * (f a)[i] := by
  rw [map_smul, Vector.getElem_smul, smul_eq_mul]

end CMlPolynomial

section CMlPolynomialEval

variable {R : Type} [CommRing R] {n : ℕ} (p q : CMlPolynomialEval R n) (r s : R) (k : ℕ)

example : 0 + p = p := by
  rw [zero_add]

example : p + q = q + p := by
  rw [add_comm]

example (f : R →+ CMlPolynomialEval R n) (a b : R) (i : ℕ) (h : i < 2 ^ n) :
    (f (a + b))[i] = (f a)[i] + (f b)[i] := by
  rw [map_add, Vector.getElem_add]

example : r • (p + q) = r • p + r • q := by
  rw [smul_add]

example : r • (0 : CMlPolynomialEval R n) = 0 := by
  rw [smul_zero]

example : (0 : R) • p = 0 := by
  rw [zero_smul]

example : (r + s) • p = r • p + s • p := by
  rw [add_smul]

example : (1 : R) • p = p := by
  rw [one_smul]

example : (r * s) • p = r • s • p := by
  rw [mul_smul]

example (i : ℕ) (h : i < 2 ^ n) : (k • p)[i] = k • p[i] := by
  rw [Vector.getElem_smul]

example (f : R →ₗ[R] CMlPolynomialEval R n) (a : R) (i : ℕ) (h : i < 2 ^ n) :
    (f (r • a))[i] = r * (f a)[i] := by
  rw [map_smul, Vector.getElem_smul, smul_eq_mul]

end CMlPolynomialEval

section SharedInstances

/-! Both representations unfold to `Vector R (2 ^ n)`, so instance search may use either
representation's instances for either type. The instances must therefore agree. -/

variable {R : Type} [CommRing R] {n : ℕ}

example : (CMlPolynomial.instAddCommMonoid : AddCommMonoid (CMlPolynomial R n)) =
    (CMlPolynomialEval.instAddCommMonoid : AddCommMonoid (CMlPolynomial R n)) := by
  with_reducible_and_instances rfl

example : (CMlPolynomial.instModule : Module R (CMlPolynomial R n)) =
    (CMlPolynomialEval.instModule : Module R (CMlPolynomial R n)) := by
  with_reducible_and_instances rfl

end SharedInstances
