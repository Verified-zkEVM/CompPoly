/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CompPoly Contributors
-/
module

public import CompPoly.Fields.Extension.Bridge

/-!
# Inversion through the norm at degree two

At degree two the modulus is `f = X^2 + c₁·X + c₀`. If `α` is a root of `f`, the other root is
`-c₁ - α`. The conjugate of `a + b·α` replaces `α` by the other root:

  `conj(a + b·α) = (a - b·c₁) - b·α`.

Multiplying out with `α^2 = -c₀ - c₁·α`, the coefficient of `α` cancels and

  `(a + b·α) · conj(a + b·α) = a·(a - b·c₁) + b^2·c₀ = N(a + b·α)`,

an element of the base field. So whenever `N(x) ≠ 0`, `x⁻¹ = N(x)⁻¹ · conj(x)`. With
`u = a - b·c₁`, that costs six base multiplications (`b·c₁`, `a·u`, `b·b`, `b^2·c₀`, and the two
products by `N(x)⁻¹`) and one base inverse. The Fermat inverse `x^(q^2 - 2)` instead spends
between `2·log₂ q` and `4·log₂ q` extension multiplications.

This file proves the formula for any monic quadratic over a field, without a cardinality or
irreducibility certificate. `Extension/Field.lean` uses those certificates to show `N(x) ≠ 0` for
`x ≠ 0`, and makes compiled code use `invQuad` for the field inverse at degree two.

## Main definitions and statements

* `Ext.conjQuad`, `Ext.normQuad`, `Ext.invQuad`: the conjugate, the norm and the norm inverse.
* `Ext.mul_conjQuad`: `x * conjQuad h x = ofBase (normQuad h x)`.
* `Ext.mul_invQuad`: `x * invQuad h x = 1` when the norm is nonzero.
* `Ext.eq_zero_of_conjQuad_eq_zero`, `Ext.invQuad_zero`: the facts the field inverse needs.
-/

@[expose] public section

namespace CompPoly.Extension.Ext

variable {F : Type*} [Field F] {P : ExtensionParams F}

/-- The conjugate `(a - b·c₁) - b·X` of `a + b·X`. Its product with `a + b·X` is the norm, an
element of the base field (`mul_conjQuad`). -/
def conjQuad (h : P.d = 2) (x : Ext P) : Ext P :=
  let a := x.coeffs[0]'(by omega)
  let b := x.coeffs[1]'(by omega)
  let c1 := P.lower[1]'(by omega)
  ofVector ⟨#[a - b * c1, -b], by simp [h]⟩

/-- The norm `a·(a - b·c₁) + b^2·c₀` of `a + b·X`. -/
def normQuad (h : P.d = 2) (x : Ext P) : F :=
  let a := x.coeffs[0]'(by omega)
  let b := x.coeffs[1]'(by omega)
  let c0 := P.lower[0]'(by omega)
  let c1 := P.lower[1]'(by omega)
  a * (a - b * c1) + b * b * c0

/-- The norm inverse `N(x)⁻¹ · conj(x)`, with the conjugate's constant coefficient computed once
and shared with the norm: six base multiplications and one base inverse. `invQuad_eq` states
it as a product. -/
def invQuad (h : P.d = 2) (x : Ext P) : Ext P :=
  let a := x.coeffs[0]'(by omega)
  let b := x.coeffs[1]'(by omega)
  let c0 := P.lower[0]'(by omega)
  let c1 := P.lower[1]'(by omega)
  let u := a - b * c1
  let ni := (a * u + b * b * c0)⁻¹
  ofVector ⟨#[u * ni, -(b * ni)], by simp [h]⟩

theorem mul_conjQuad (h : P.d = 2) (x : Ext P) : x * conjQuad h x = ofBase (normQuad h x) := by
  change mul x _ = _
  rw [mul_eq_mulQuad h]
  revert h x
  obtain ⟨d, two_le, lower, q⟩ := P
  intro h x
  change d = 2 at h
  subst h
  ext ⟨m, hm⟩
  rcases m with _ | _ | m
  · simp [mulQuad, conjQuad, normQuad, coeff, ofVector, ofBase, ofFn]
  · simp [mulQuad, conjQuad, normQuad, coeff, ofVector, ofBase, ofFn]
    ring
  · exact absurd hm (by simp)

theorem invQuad_eq (h : P.d = 2) (x : Ext P) :
    invQuad h x = ofBase (normQuad h x)⁻¹ * conjQuad h x := by
  change _ = mul _ _
  rw [mul_eq_mulQuad h]
  revert h x
  obtain ⟨d, two_le, lower, q⟩ := P
  intro h x
  change d = 2 at h
  subst h
  ext ⟨m, hm⟩
  rcases m with _ | _ | m
  · simp [mulQuad, conjQuad, normQuad, invQuad, coeff, ofVector, ofBase, ofFn]
    ring
  · simp [mulQuad, conjQuad, normQuad, invQuad, coeff, ofVector, ofBase, ofFn]
    ring
  · exact absurd hm (by simp)

theorem mul_invQuad (h : P.d = 2) {x : Ext P} (hn : normQuad h x ≠ 0) :
    x * invQuad h x = 1 := by
  rw [invQuad_eq, mul_left_comm, mul_conjQuad]
  change ofBaseRingHom P _ * ofBaseRingHom P _ = 1
  rw [← map_mul, inv_mul_cancel₀ hn, map_one]

/-- Only zero has conjugate zero. -/
theorem eq_zero_of_conjQuad_eq_zero (h : P.d = 2) {x : Ext P} (hc : conjQuad h x = 0) :
    x = 0 := by
  revert h x
  obtain ⟨d, two_le, lower, q⟩ := P
  intro h x hc
  change d = 2 at h
  subst h
  have h0 := congrArg (fun z => coeff z 0) hc
  have h1 := congrArg (fun z => coeff z 1) hc
  simp only [coeff_zero] at h0 h1
  simp [conjQuad, coeff, ofVector] at h0 h1
  ext ⟨m, hm⟩
  rw [coeff_zero]
  rcases m with _ | _ | m
  · simpa [coeff, h1] using h0
  · simpa [coeff] using h1
  · exact absurd hm (by simp)

/-- The norm inverse sends zero to zero, as the field inverse must. -/
theorem invQuad_zero (h : P.d = 2) : invQuad h (0 : Ext P) = 0 := by
  have h0 : (0 : Ext P).coeffs[0]'(by omega) = 0 := coeff_zero (P := P) ⟨0, by omega⟩
  have h1 : (0 : Ext P).coeffs[1]'(by omega) = 0 := coeff_zero (P := P) ⟨1, by omega⟩
  have hn : normQuad h (0 : Ext P) = 0 := by simp [normQuad, h0, h1]
  rw [invQuad_eq, hn, inv_zero, ofBase_zero, zero_mul]

end CompPoly.Extension.Ext
