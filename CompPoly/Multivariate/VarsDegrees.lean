/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fawad Haider
-/
module

public import CompPoly.Multivariate.Operations
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Lemmas for `CMvPolynomial.vars` and `CMvPolynomial.degrees`

Correctness lemmas relating `vars`, `degrees`, and `degreeOf` to Mathlib's `MvPolynomial`.

The bounds on `degreeOf` of constants, variables, sums, products and powers
(`degreeOf_C`, `degreeOf_X`, `degreeOf_add_le`, `degreeOf_mul_le`, `degreeOf_pow_le`) transfer
the Mathlib lemmas of the same names through `fromCMvPolynomial`.

## TODO
- `vars_mul_subset`: prove `(p * q).vars ⊆ p.vars ∪ q.vars`, mirroring `MvPolynomial.vars_mul`.
-/

@[expose] public section
namespace CPoly

open CMvPolynomial

variable {n : ℕ} {R : Type*}

/-- `i ∈ p.vars` iff `0 < p.degreeOf i`. -/
@[simp]
lemma mem_vars_iff_degreeOf_pos [Zero R]
    (i : Fin n) (p : CMvPolynomial n R) :
    i ∈ p.vars ↔ 0 < p.degreeOf i := by
  simp [CMvPolynomial.vars]

/-- `degrees` agrees with `MvPolynomial.degrees` via `fromCMvPolynomial`. -/
lemma degrees_equiv [CommSemiring R] [BEq R] [LawfulBEq R]
    (p : CMvPolynomial n R) :
    p.degrees = (fromCMvPolynomial p).degrees := by
  ext i
  have hdeg : p.degreeOf i = (fromCMvPolynomial p).degreeOf i :=
    congrFun (degreeOf_equiv (S := R) (p := p)) i
  simpa [degreeOf_eq_count_degrees, MvPolynomial.degreeOf_def] using hdeg

/-- `vars` agrees with `MvPolynomial.vars` via `fromCMvPolynomial`. -/
lemma vars_equiv [CommSemiring R] [BEq R] [LawfulBEq R]
    (p : CMvPolynomial n R) :
    p.vars = (fromCMvPolynomial p).vars := by
  ext i
  rw [mem_vars_iff_degreeOf_pos]
  have hdeg : p.degreeOf i = (fromCMvPolynomial p).degreeOf i :=
    congrFun (degreeOf_equiv (S := R) (p := p)) i
  rw [hdeg, MvPolynomial.degreeOf_def, MvPolynomial.vars_def]
  simpa [Multiset.mem_toFinset] using
    (Multiset.count_pos (a := i) (s := (fromCMvPolynomial p).degrees))

/-- `(0 : CMvPolynomial n R).degreeOf i = 0`. -/
@[simp]
lemma degreeOf_zero [Zero R] [BEq R] [LawfulBEq R]
    (i : Fin n) :
    (0 : CMvPolynomial n R).degreeOf i = 0 := by
  have hmonomials_zero : Lawful.monomials (0 : CMvPolynomial n R) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hm
    exact Lawful.not_mem_zero (x := m) ((Lawful.mem_monomials_iff).1 hm)
  simp [CMvPolynomial.degreeOf, hmonomials_zero]

/-- `(0 : CMvPolynomial n R).degrees = 0`. -/
@[simp]
lemma degrees_zero [Zero R] [BEq R] [LawfulBEq R] :
    (0 : CMvPolynomial n R).degrees = 0 := by
  simp [CMvPolynomial.degrees, degreeOf_zero]

/-- `(0 : CMvPolynomial n R).vars = ∅`. -/
@[simp]
lemma vars_zero [Zero R] [BEq R] [LawfulBEq R] :
    (0 : CMvPolynomial n R).vars = ∅ := by
  simp [CMvPolynomial.vars, degreeOf_zero]

/-- `(1 : CMvPolynomial n R).degrees = 0`. -/
@[simp]
lemma degrees_one [CommSemiring R] [BEq R] [LawfulBEq R] :
    (1 : CMvPolynomial n R).degrees = 0 := by
  simp [degrees_equiv, map_one]

/-- `(p + q).vars ⊆ p.vars ∪ q.vars`. -/
lemma vars_add_subset [CommSemiring R] [BEq R] [LawfulBEq R]
    (p q : CMvPolynomial n R) :
    (p + q).vars ⊆ p.vars ∪ q.vars := by
  rw [vars_equiv (p := p + q), vars_equiv (p := p), vars_equiv (p := q)]
  simpa [map_add] using
    (MvPolynomial.vars_add_subset (fromCMvPolynomial p) (fromCMvPolynomial q))

/-! ## Per-variable degree of constants, variables, sums, products and powers -/

section DegreeOf

variable [CommSemiring R] [BEq R] [LawfulBEq R]

omit [BEq R] [LawfulBEq R] in
/-- `degreeOf` agrees with Mathlib's `MvPolynomial.degreeOf` after `fromCMvPolynomial`. -/
private lemma degreeOf_eq_degreeOf_fromCMvPolynomial (i : Fin n) (p : CMvPolynomial n R) :
    p.degreeOf i = (fromCMvPolynomial p).degreeOf i :=
  congrFun (degreeOf_equiv (S := R) (p := p)) i

/-- A constant has degree `0` in every variable. -/
@[simp]
lemma degreeOf_C (c : R) (i : Fin n) : (CMvPolynomial.C c : CMvPolynomial n R).degreeOf i = 0 := by
  rw [degreeOf_eq_degreeOf_fromCMvPolynomial, fromCMvPolynomial_C, MvPolynomial.degreeOf_C]

/-- The variable `X j` has degree `1` in variable `j` and degree `0` in every other variable. -/
lemma degreeOf_X [Nontrivial R] (i j : Fin n) :
    (CMvPolynomial.X j : CMvPolynomial n R).degreeOf i = if i = j then 1 else 0 := by
  rw [degreeOf_eq_degreeOf_fromCMvPolynomial, fromCMvPolynomial_X, MvPolynomial.degreeOf_X]

/-- The degree of a sum in variable `i` is at most the larger of the two degrees. -/
lemma degreeOf_add_le (i : Fin n) (p q : CMvPolynomial n R) :
    (p + q).degreeOf i ≤ max (p.degreeOf i) (q.degreeOf i) := by
  simp only [degreeOf_eq_degreeOf_fromCMvPolynomial, CPoly.map_add]
  exact MvPolynomial.degreeOf_add_le i _ _

/-- The degree of a product in variable `i` is at most the sum of the two degrees. -/
lemma degreeOf_mul_le (i : Fin n) (p q : CMvPolynomial n R) :
    (p * q).degreeOf i ≤ p.degreeOf i + q.degreeOf i := by
  simp only [degreeOf_eq_degreeOf_fromCMvPolynomial, CPoly.map_mul]
  exact MvPolynomial.degreeOf_mul_le i _ _

/-- The degree of `p ^ k` in variable `i` is at most `k` times the degree of `p`. -/
lemma degreeOf_pow_le (i : Fin n) (p : CMvPolynomial n R) (k : ℕ) :
    (p ^ k).degreeOf i ≤ k * p.degreeOf i := by
  simp only [degreeOf_eq_degreeOf_fromCMvPolynomial, ← coe_polyRingEquiv, map_pow]
  exact MvPolynomial.degreeOf_pow_le i _ k

end DegreeOf

attribute [grind =] mem_vars_iff_degreeOf_pos
attribute [grind =] degreeOf_zero degrees_zero vars_zero degrees_one

end CPoly
