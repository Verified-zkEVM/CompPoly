/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/
module

public meta import CompPoly.Multivariate.Basic
public import CompPoly.Multivariate.Basic

/-!
# Multivariate multiplication tests

Concrete checks for `Unlawful.mul`, which implements `*` on `CMvPolynomial`. The tests compare
products with expected polynomials, check that zero coefficients are removed, and compare the
result with a reference fold that puts the accumulator on the right of each addition, both on
`CMvPolynomial` and directly on `Unlawful` values that store zero coefficients.
-/

public meta section

namespace CompPolyTests.MultivariateUnlawful

open CPoly CMvPolynomial

/-- `Σ_{i<k} (i+1) x^i` in two variables. -/
private def px (k : ℕ) : CMvPolynomial 2 ℤ :=
  (List.range k).foldl (fun p i ↦ p + monomial #v[i, 0] ((i : ℤ) + 1)) 0

/-- `Σ_{j<k} (j+2) y^j` in two variables. -/
private def py (k : ℕ) : CMvPolynomial 2 ℤ :=
  (List.range k).foldl (fun p j ↦ p + monomial #v[0, j] ((j : ℤ) + 2)) 0

/-- The nested fold with the accumulator on the right of each addition. -/
private def mulRef (p₁ p₂ : Unlawful 2 ℤ) : Unlawful 2 ℤ :=
  p₁.foldl (init := 0)
    fun p m₁ c₁ ↦
      (p₂.foldl (init := 0) fun p' m₂ c₂ ↦ {(m₁ + m₂, c₁ * c₂)} + p') + p

-- `(1 + 2x)(3 + y) = 3 + 6x + y + 2xy`
#guard (monomial #v[0, 0] 1 + monomial #v[1, 0] 2 : CMvPolynomial 2 ℤ) *
    (monomial #v[0, 0] 3 + monomial #v[0, 1] 1) =
  monomial #v[0, 0] 3 + monomial #v[1, 0] 6 + monomial #v[0, 1] 1 + monomial #v[1, 1] 2

-- `(x + 1)(x - 1) = x^2 - 1`: the `x` terms cancel and leave no zero coefficient.
#guard ((monomial #v[1, 0] 1 + monomial #v[0, 0] 1 : CMvPolynomial 2 ℤ) *
    (monomial #v[1, 0] 1 + monomial #v[0, 0] (-1))).1.toList =
  (monomial #v[2, 0] 1 + monomial #v[0, 0] (-1) : CMvPolynomial 2 ℤ).1.toList

#guard (px 5 * 0).1.toList = []
#guard (0 * px 5).1.toList = []

-- `px 30 * py 30` has 900 terms, and the coefficient of `x^i y^j` is `(i + 1)(j + 2)`.
#guard (px 30 * py 30).1.size = 900
#guard coeff #v[29, 29] (px 30 * py 30) = 30 * 31
#guard coeff #v[7, 3] (px 30 * py 30) = 8 * 5

-- The product agrees with the reference fold, term by term.
#guard (px 30 * py 30).1.toList = (mulRef (px 30).1 (py 30).1).toList
#guard (py 12 * px 9).1.toList = (mulRef (py 12).1 (px 9).1).toList

/-- `x + 1` and `x - 1` with an explicit zero coefficient on `y`. -/
private def u₁ : Unlawful 2 ℤ := .ofList [(#v[1, 0], 1), (#v[0, 0], 1), (#v[0, 1], 0)]
private def u₂ : Unlawful 2 ℤ := .ofList [(#v[1, 0], 1), (#v[0, 0], -1)]

-- On `Unlawful`, the cancelled `x` term and the zero terms stay as stored zeros, and the result
-- agrees with the reference fold.
#guard (u₁ * u₂).toList = (mulRef u₁ u₂).toList
#guard (u₂ * u₁).toList = (mulRef u₂ u₁).toList
#guard (u₁ * u₂).toList.contains (#v[1, 0], 0)
#guard (u₁ * u₂).size = 5

end CompPolyTests.MultivariateUnlawful
