/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Derek Sorensen
-/
module

public import CompPoly.Multivariate.VarsDegrees

/-!
  # Multivariate Vars/Degrees Tests

  Basic sanity checks for `vars`, `degrees`, and `degreeOf`.
-/

@[expose] public section

namespace CPoly

open CMvPolynomial

-- TODO: add nontrivial examples relating `vars`/`degrees` to explicit monomials.

example (i : Fin 3) : (0 : CMvPolynomial 3 ℚ).degreeOf i = 0 := by
  simp [degreeOf_zero]

example : (0 : CMvPolynomial 3 ℚ).degrees = 0 := by
  simp [degrees_zero]

example : (0 : CMvPolynomial 3 ℚ).vars = ∅ := by
  simp [vars_zero]

example : (1 : CMvPolynomial 3 ℚ).degrees = 0 := by
  simp [degrees_one]

example (p : CMvPolynomial 3 ℚ) (i : Fin 3) :
    i ∈ p.vars ↔ 0 < p.degreeOf i := by
  simp [mem_vars_iff_degreeOf_pos]

/-! ## Degree bounds for constants, variables, sums, products and powers -/

example (c : ℚ) (i : Fin 3) : (CMvPolynomial.C c : CMvPolynomial 3 ℚ).degreeOf i = 0 :=
  degreeOf_C c i

example : (CMvPolynomial.X 1 : CMvPolynomial 3 ℚ).degreeOf 1 = 1 := by
  rw [degreeOf_X]
  rfl

example : (CMvPolynomial.X 1 : CMvPolynomial 3 ℚ).degreeOf 2 = 0 := by
  rw [degreeOf_X]
  rfl

-- The product `X 0 * X 1` has degree at most `1` in variable `0`.
example :
    (CMvPolynomial.X 0 * CMvPolynomial.X 1 : CMvPolynomial 3 ℚ).degreeOf 0 ≤ 1 := by
  refine (degreeOf_mul_le 0 _ _).trans ?_
  rw [degreeOf_X, degreeOf_X]
  decide

-- The sum `X 0 + C 5` has degree at most `1` in variable `0`.
example :
    (CMvPolynomial.X 0 + CMvPolynomial.C 5 : CMvPolynomial 3 ℚ).degreeOf 0 ≤ 1 := by
  refine (degreeOf_add_le 0 _ _).trans ?_
  rw [degreeOf_X, degreeOf_C]
  decide

-- The power `X 2 ^ 4` has degree at most `4` in variable `2`.
example : (CMvPolynomial.X 2 ^ 4 : CMvPolynomial 3 ℚ).degreeOf 2 ≤ 4 := by
  refine (degreeOf_pow_le 2 _ 4).trans ?_
  rw [degreeOf_X]
  decide

end CPoly
