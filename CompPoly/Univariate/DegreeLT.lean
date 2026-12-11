/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Univariate.DivisionCorrectness
public import CompPoly.Univariate.Lagrange
public import CompPoly.Univariate.ToPoly.Degree

/-!
# Polynomials of bounded degree

This file gives the polynomials of degree less than `n` a short name and an API: the Mathlib view,
evaluation, closure under ring operations, Lagrange interpolation and division by a monic
polynomial.

The carrier is the subtype `↥(degreeLT n)` of `CompPoly.Univariate.Linear`, which already has the
membership lemmas, the module structure, the finite enumeration and the coefficient equivalence.
`DegreeLT R n` is a reducible name for that subtype, and every existing instance on it applies.

Interpolation and division into the carrier are computable. The Mathlib view `DegreeLT.toPoly` is
noncomputable and serves only in proofs.

The cutoffs of `DegreeLT.divByMonic` and `DegreeLT.interpolate` are `n - q.natDegree` and `s.card`.
Lean does not reduce them to numerals outside this file, even for a concrete divisor or index set.
`DegreeLT.castLE` moves such a value to a named cutoff: a caller proves the inequality, for example
from a `natDegree` lemma with `omega`, or from `Finset.card_univ` with `simp`.

## Main definitions

* `CPolynomial.DegreeLT R n`: the computable polynomials of degree less than `n`.
* `CPolynomial.DegreeLT.toPoly`: the Mathlib view, into `Polynomial.degreeLT R n`.
* `CPolynomial.DegreeLT.interpolate`: the Lagrange interpolant on `s`, of degree less than `#s`.
* `CPolynomial.DegreeLT.divByMonic`: the quotient by a monic `q`, of degree less than
  `n - q.natDegree`.
* `CPolynomial.DegreeLT.castLE`: the same polynomial at a larger or equal cutoff.

## Main statements

* `CPolynomial.DegreeLT.toPoly_injective`, `CPolynomial.DegreeLT.toPoly_surjective`: the Mathlib
  view is a bijection.
* `CPolynomial.DegreeLT.eval_eq_eval_toPoly`: evaluation agrees with the Mathlib view.
* `CPolynomial.neg_mem_degreeLT`, `CPolynomial.sub_mem_degreeLT`: `degreeLT n` is closed under
  negation and subtraction.
* `CPolynomial.mul_mem_degreeLT`: the product of polynomials of degree less than `m` and `n` has
  degree less than `m + n - 1`.
* `CPolynomial.divByMonic_mem_degreeLT`: the quotient of a polynomial of degree less than `n` by a
  monic `q` has degree less than `n - q.natDegree`.

The membership and evaluation lemmas of the interpolant, `CLagrange.interpolate_mem_degreeLT` and
`CLagrange.eval_interpolate_at_node`, are in `CompPoly.Univariate.Lagrange`.
-/

public section

open scoped Polynomial

namespace CompPoly

namespace CPolynomial

/-- `DegreeLT R n` is the type of computable polynomials of degree less than `n`. It is a
reducible name for the subtype `↥(degreeLT n)`, so the instances on that subtype apply to it.
At `n = 0` it contains only the zero polynomial. -/
abbrev DegreeLT (R : Type*) [Zero R] (n : ℕ) : Type _ :=
  ↥(degreeLT (R := R) n)

/-! ### Closure under ring operations -/

/-- `degreeLT n` is closed under negation. -/
theorem neg_mem_degreeLT {R : Type*} [Ring R] [BEq R] [LawfulBEq R] {n : ℕ} {p : CPolynomial R}
    (hp : p ∈ degreeLT (R := R) n) : -p ∈ degreeLT (R := R) n := by
  rw [degreeLT_toPoly] at hp ⊢
  rw [toPoly_neg]
  exact Submodule.neg_mem _ hp

/-- `degreeLT n` is closed under subtraction. -/
theorem sub_mem_degreeLT {R : Type*} [Ring R] [BEq R] [LawfulBEq R] {n : ℕ}
    {p q : CPolynomial R} (hp : p ∈ degreeLT (R := R) n) (hq : q ∈ degreeLT (R := R) n) :
    p - q ∈ degreeLT (R := R) n := by
  rw [degreeLT_toPoly] at hp hq ⊢
  rw [toPoly_sub]
  exact Submodule.sub_mem _ hp hq

/-- The product of a polynomial of degree less than `m` and a polynomial of degree less than `n`
has degree less than `m + n - 1`. The bound also holds when `m` or `n` is zero, because a factor
is then zero. -/
theorem mul_mem_degreeLT {R : Type*} [Semiring R] [BEq R] [LawfulBEq R] {m n : ℕ}
    {p q : CPolynomial R} (hp : p ∈ degreeLT (R := R) m) (hq : q ∈ degreeLT (R := R) n) :
    p * q ∈ degreeLT (R := R) (m + n - 1) := by
  rw [degreeLT_toPoly, Polynomial.mem_degreeLT] at hp hq ⊢
  rw [toPoly_mul]
  by_cases hp0 : p.toPoly = 0
  · rw [hp0, MulZeroClass.zero_mul, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  by_cases hq0 : q.toPoly = 0
  · rw [hq0, MulZeroClass.mul_zero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  have hpm := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
  have hqn := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hq
  have hlt : (p.toPoly * q.toPoly).natDegree < m + n - 1 :=
    Polynomial.natDegree_mul_le.trans_lt (by omega)
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hlt)

/-! ### Division by a monic polynomial -/

/-- The quotient of a polynomial of degree less than `n` by a monic polynomial `q` has degree
less than `n - q.natDegree`. If `q.natDegree ≥ n`, the quotient is zero. -/
theorem divByMonic_mem_degreeLT {R : Type*} [CommRing R] [BEq R] [LawfulBEq R] [Nontrivial R]
    {n : ℕ} {p q : CPolynomial R} (hq : q.monic) (hp : p ∈ degreeLT (R := R) n) :
    p.divByMonic q ∈ degreeLT (R := R) (n - q.natDegree) := by
  rw [degreeLT_toPoly, Polynomial.mem_degreeLT] at hp ⊢
  rw [divByMonic_toPoly_eq_divByMonic p q hq, natDegree_toPoly]
  have hmonic : q.toPoly.Monic := (monic_toPoly_iff q).mp hq
  by_cases h0 : p.toPoly /ₘ q.toPoly = 0
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  have hdeg : q.toPoly.degree ≤ p.toPoly.degree :=
    not_lt.mp fun h ↦ h0 ((Polynomial.divByMonic_eq_zero_iff hmonic).mpr h)
  have hp0 : p.toPoly ≠ 0 := fun h ↦ h0 (by rw [h, Polynomial.zero_divByMonic])
  have hpn := (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hp
  have hqp := Polynomial.natDegree_le_natDegree hdeg
  rw [← Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.natDegree_divByMonic _ hmonic]
  omega

namespace DegreeLT

/-! ### Changing the cutoff -/

/-- `castLE h p` is the polynomial of `p`, viewed at the cutoff `m ≥ n`. It is computable and
keeps the underlying polynomial. Use it to move a quotient at cutoff `n - q.natDegree` or an
interpolant at cutoff `s.card` to a named cutoff. -/
def castLE {R : Type*} [Zero R] {n m : ℕ} (h : n ≤ m) (p : DegreeLT R n) : DegreeLT R m :=
  ⟨p.1, mem_degreeLT_iff_size_le.mpr ((mem_degreeLT_iff_size_le.mp p.2).trans h)⟩

/-- The polynomial of `castLE h p` is the polynomial of `p`. -/
@[simp]
theorem val_castLE {R : Type*} [Zero R] {n m : ℕ} (h : n ≤ m) (p : DegreeLT R n) :
    (castLE h p).1 = p.1 := by
  rfl

/-! ### The Mathlib view -/

section ToPoly

variable {R : Type*} [Semiring R] [BEq R] [LawfulBEq R] {n : ℕ}

/-- The Mathlib view of a polynomial of degree less than `n`, as an element of
`Polynomial.degreeLT R n`. It is noncomputable and serves only in proofs. -/
noncomputable def toPoly (p : DegreeLT R n) : Polynomial.degreeLT R n :=
  ⟨p.1.toPoly, degreeLT_toPoly.mp p.2⟩

/-- Coercing `p.toPoly` to `Polynomial R` gives `p.1.toPoly`. -/
@[simp]
theorem coe_toPoly (p : DegreeLT R n) : (p.toPoly : R[X]) = p.1.toPoly := by
  rfl

/-- The Mathlib view is injective. -/
theorem toPoly_injective : Function.Injective (toPoly (R := R) (n := n)) := by
  intro p q h
  exact Subtype.ext (toPoly_inj.mp (congrArg Subtype.val h))

/-- Every Mathlib polynomial of degree less than `n` is the view of a computable one. -/
theorem toPoly_surjective : Function.Surjective (toPoly (R := R) (n := n)) := by
  rintro ⟨f, hf⟩
  obtain ⟨p, hp⟩ := (exists_degreeLT_toPoly_iff n (· = f)).mpr
    ⟨f, Polynomial.mem_degreeLT.mp hf, rfl⟩
  exact ⟨p, Subtype.ext hp⟩

/-- Evaluating a polynomial of degree less than `n` agrees with evaluating its Mathlib view. -/
theorem eval_eq_eval_toPoly (p : DegreeLT R n) (z : R) :
    p.1.eval z = (p.toPoly : R[X]).eval z := by
  rw [coe_toPoly]
  exact eval_toPoly z p.1

end ToPoly

/-! ### Interpolation and division into the carrier -/

/-- The Lagrange interpolant of the values `y` at the nodes `x` on `s`, as a polynomial of degree
less than `#s`. The nodes must be injective on `s`. The interpolant is computable. -/
def interpolate {R : Type*} [Field R] [BEq R] [LawfulBEq R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → R) (hx : Set.InjOn x s) (y : ι → R) : DegreeLT R s.card :=
  ⟨CLagrange.interpolate s x y, CLagrange.interpolate_mem_degreeLT hx y⟩

/-- The polynomial of `DegreeLT.interpolate s x hx y` is `CLagrange.interpolate s x y`. -/
@[simp]
theorem val_interpolate {R : Type*} [Field R] [BEq R] [LawfulBEq R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → R) (hx : Set.InjOn x s) (y : ι → R) :
    (interpolate s x hx y).1 = CLagrange.interpolate s x y := by
  rfl

/-- The quotient of `p` by a monic polynomial `q`, as a polynomial of degree less than
`n - q.natDegree`. The quotient is computable. -/
def divByMonic {R : Type*} [CommRing R] [BEq R] [LawfulBEq R] [Nontrivial R] {n : ℕ}
    (p : DegreeLT R n) (q : CPolynomial R) (hq : q.monic) : DegreeLT R (n - q.natDegree) :=
  ⟨p.1.divByMonic q, divByMonic_mem_degreeLT hq p.2⟩

/-- The polynomial of `p.divByMonic q hq` is `p.1.divByMonic q`. -/
@[simp]
theorem val_divByMonic {R : Type*} [CommRing R] [BEq R] [LawfulBEq R] [Nontrivial R] {n : ℕ}
    (p : DegreeLT R n) (q : CPolynomial R) (hq : q.monic) :
    (p.divByMonic q hq).1 = p.1.divByMonic q := by
  rfl

end DegreeLT

end CPolynomial

end CompPoly
