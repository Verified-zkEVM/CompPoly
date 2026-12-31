/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma
-/
module

import all CompPoly.Univariate.Basic
import all CompPoly.Univariate.Raw.Ops
public import CompPoly.Univariate.Basic

/-!
# Stored sizes of canonical polynomials

The number of stored coefficients is at most `d` exactly when the degree is below `d`.
This works at `d = 0` because the zero polynomial has degree `⊥`. Its natural degree
is zero, so the corresponding test with `natDegree` requires a positive cap.
For arithmetic operations, trimming can shorten the arrays returned by raw operations.

The bounds on constants, subtraction, linear factors, degree and multiplication adapt
ArkLib's `ToCompPoly/Univariate/Size.lean` under Apache 2.0.
-/

public section

namespace CompPoly.CPolynomial

variable {R : Type*}

/-- The size counts the entries of the underlying coefficient array. -/
theorem size_eq_val_size [Zero R] (p : CPolynomial R) : p.size = p.val.size := by rfl

/-- A degree cutoff bounds the stored size even when the cutoff is zero. -/
theorem size_le_iff_degree_lt [Zero R] (p : CPolynomial R) {d : ℕ} :
    p.val.size ≤ d ↔ p.degree < d := by
  cases hs : p.val.size <;> simp [degree, hs]

/-- The stored size is a strict upper bound on the degree, including for zero. -/
theorem degree_lt_size [Zero R] (p : CPolynomial R) : p.degree < p.val.size :=
  (size_le_iff_degree_lt p).mp le_rfl

/-- The natural degree uses truncated subtraction for the empty array. -/
theorem natDegree_eq_size_sub_one [Zero R] (p : CPolynomial R) :
    p.natDegree = p.val.size - 1 := by
  cases hs : p.val.size <;> simp only [natDegree, hs, Nat.add_sub_cancel, Nat.zero_sub]

/-- Exactly the zero polynomial has an empty coefficient array. -/
theorem size_eq_zero_iff [Zero R] (p : CPolynomial R) : p.val.size = 0 ↔ p = 0 :=
  ⟨fun h => CPolynomial.ext (Array.eq_empty_of_size_eq_zero h), by rintro rfl; rfl⟩

/-- The zero polynomial is the only exception to counting one more slot than the degree. -/
theorem size_eq_natDegree_add_one_iff [Zero R] (p : CPolynomial R) :
    p.val.size = p.natDegree + 1 ↔ p ≠ 0 := by
  rw [natDegree_eq_size_sub_one, Ne, ← size_eq_zero_iff]
  omega

/-- For a positive cap, testing the array length suffices to test the degree. -/
theorem size_le_iff_natDegree_lt [Zero R] (p : CPolynomial R) {d : ℕ}
    (hd : 0 < d) : p.val.size ≤ d ↔ p.natDegree < d := by
  rw [natDegree_eq_size_sub_one]
  omega

/-- A strict natural-degree bound bounds the stored coefficient count. -/
theorem size_le_of_natDegree_lt [Zero R] (p : CPolynomial R) {d : ℕ}
    (h : p.natDegree < d) : p.val.size ≤ d :=
  (size_le_iff_natDegree_lt p (Nat.zero_lt_of_lt h)).mpr h

/-- A canonical coefficient array has at most one more entry than its natural degree. -/
theorem size_le_natDegree_add_one [Zero R] (p : CPolynomial R) :
    p.val.size ≤ p.natDegree + 1 :=
  size_le_of_natDegree_lt p (Nat.lt_succ_self _)

/-- A canonical constant stores at most one coefficient. -/
theorem size_C_le [Zero R] [BEq R] [LawfulBEq R] (x : R) :
    (C x).val.size ≤ 1 :=
  (Raw.Trim.size_le_size (Raw.C x)).trans_eq (Raw.size_C x)

/-- A sum stores at most as many coefficients as its longer summand. -/
theorem size_add_le [Semiring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) : (p + q).val.size ≤ max p.val.size q.val.size :=
  (Raw.Trim.size_le_size (Raw.addRaw p.val q.val)).trans_eq Raw.size_addRaw

/-- Repeated addition can drop trailing coefficients but cannot add slots. -/
theorem size_nsmul_le [Semiring R] [BEq R] [LawfulBEq R]
    (n : ℕ) (p : CPolynomial R) : (n • p).val.size ≤ p.val.size :=
  (Raw.Trim.size_le_size (Raw.nsmulRaw n p.val)).trans_eq Array.size_map

/-- Scaling the coefficients does not increase the stored size. -/
theorem size_smul_le [Semiring R] [BEq R] [LawfulBEq R]
    (r : R) (p : CPolynomial R) : (r • p).val.size ≤ p.val.size :=
  (Raw.Trim.size_le_size (Raw.smul r p.val)).trans_eq (Raw.size_smul r p.val)

/-- Negation preserves the coefficient count. -/
theorem size_neg [Ring R] [BEq R] [LawfulBEq R] (p : CPolynomial R) :
    (-p).val.size = p.val.size :=
  Array.size_map

/-- Canonical subtraction stores at most the larger input size. -/
theorem size_sub_le [Ring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) : (p - q).val.size ≤ max p.val.size q.val.size :=
  (size_add_le p (-q)).trans_eq (congrArg (max p.val.size) (size_neg q))

/-- The variable polynomial stores its zero constant and unit linear coefficient. -/
@[simp]
theorem size_X [Semiring R] [BEq R] [LawfulBEq R] [Nontrivial R] :
    (X : CPolynomial R).val.size = 2 := by rfl

/-- A linear monic factor stores at most two coefficients. -/
theorem size_X_sub_C_le [Ring R] [BEq R] [LawfulBEq R]
    [Nontrivial R] (x : R) : (X - C x).val.size ≤ 2 :=
  (size_sub_le X (C x)).trans (max_le size_X.le ((size_C_le x).trans (by decide)))

/-- Canonical multiplication stores no more coefficients than its padded convolution. -/
theorem size_mul_le [Semiring R] [BEq R] [LawfulBEq R]
    (p q : CPolynomial R) : (p * q).val.size ≤ p.val.size + q.val.size - 1 :=
  (Raw.Trim.size_le_size _).trans (Raw.size_mulRaw_le _ _)

end CompPoly.CPolynomial
