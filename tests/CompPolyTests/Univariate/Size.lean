/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/
module

import CompPoly.Univariate.Size

/-!
# Stored sizes through the public canonical polynomial API

The degree tests use only a zero on the coefficient type. The zero polynomial and
a nonzero constant explain why a zero cap cannot be treated as a strict natural-degree bound.
-/

public section

namespace CompPoly.CPolynomial

variable {R : Type*}

example [Zero R] (p : CPolynomial R) (n : ℕ) :
    p.size ≤ n + 1 ↔ p.natDegree ≤ n := by
  rw [size_eq_val_size, size_le_iff_natDegree_lt p (Nat.succ_pos n), Nat.lt_succ_iff]

-- The degree cutoff includes the zero polynomial even at zero.
example [Zero R] (p : CPolynomial R) : p.degree < (0 : WithBot ℕ) ↔ p = 0 := by
  rw [← Nat.cast_zero, ← size_le_iff_degree_lt, Nat.le_zero, size_eq_zero_iff]

example : (0 : CPolynomial ℤ).val.size ≤ 0 ∧ ¬ (0 : CPolynomial ℤ).natDegree < 0 :=
  ⟨((size_eq_zero_iff _).mpr rfl).le, Nat.not_lt_zero _⟩

example : (C (1 : ℤ)).val.size = 1 ∧ (C (1 : ℤ)).natDegree = 0 := by
  have nonzero : C (1 : ℤ) ≠ 0 := by
    intro h
    have bad := (eq_zero_iff_coeff_zero.mp h) 0
    simp only [coeff_C, ↓reduceIte, one_ne_zero] at bad
  have h := natDegree_C (1 : ℤ)
  exact ⟨((size_eq_natDegree_add_one_iff _).mpr nonzero).trans
    (congrArg (· + 1) h), h⟩

-- Cancellation can make the subtraction bound strict.
example : ((X : CPolynomial ℤ) - X).val.size < (X : CPolynomial ℤ).val.size := by
  rw [sub_self, size_X, (size_eq_zero_iff _).mpr rfl]
  decide

example [Ring R] [BEq R] [LawfulBEq R] [Nontrivial R] (x : R) (p : CPolynomial R) :
    ((X - C x) * p).val.size ≤ p.val.size + 1 := by
  have h := size_mul_le (X - C x) p
  have := size_X_sub_C_le x
  omega

end CompPoly.CPolynomial
