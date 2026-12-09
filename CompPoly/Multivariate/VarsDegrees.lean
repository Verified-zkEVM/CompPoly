/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fawad Haider
-/
module

public import CompPoly.Multivariate.MvPolyEquiv.Eval
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Lemmas for `CMvPolynomial.vars` and `CMvPolynomial.degrees`

Correctness lemmas relating `vars`, `degrees`, and `degreeOf` to Mathlib's `MvPolynomial`.

The bounds on `degreeOf` of constants, variables, sums, products and powers
(`degreeOf_C`, `degreeOf_X`, `degreeOf_add_le`, `degreeOf_mul_le`, `degreeOf_pow_le`) have the
statements of the Mathlib lemmas of the same names. They are proved on the sparse representation
rather than transferred from Mathlib, so each assumes only the coefficient operations its
statement uses. All five assume `Zero R`, `BEq R` and `LawfulBEq R`, which the representation and
its constructors need. In addition, `degreeOf_X` assumes `One R` and `NeZero (1 : R)`,
`degreeOf_add_le` assumes `Add R`, `degreeOf_mul_le` assumes `Add R` and `Mul R`, and
`degreeOf_pow_le` assumes `Add R`, `Mul R` and `NatCast R`. The proofs use
three facts about the representation. Normalization (`Lawful.fromUnlawful`) only removes
monomials, a sum has no monomial outside the two summands, and every monomial of a product is a
sum of a monomial of each factor.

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

open Std

/-! ### Monomials of the sparse representation -/

/-- A degree bound is a bound on every monomial of the polynomial. -/
private lemma degreeOf_le_iff_forall_mem [Zero R] {i : Fin n} {p : CMvPolynomial n R} {d : ℕ} :
    p.degreeOf i ≤ d ↔ ∀ m ∈ p, m.degreeOf i ≤ d := by
  simp only [CMvPolynomial.degreeOf, Finset.sup_le_iff, List.mem_toFinset,
    Lawful.mem_monomials_iff]

/-- Every monomial of `p` has degree at most `p.degreeOf i` in variable `i`. -/
private lemma degreeOf_le_of_mem [Zero R] {i : Fin n} {p : CMvPolynomial n R}
    {m : CMvMonomial n} (h : m ∈ p) : m.degreeOf i ≤ p.degreeOf i :=
  degreeOf_le_iff_forall_mem.mp le_rfl m h

/-- Normalization only removes monomials. -/
private lemma mem_of_mem_fromUnlawful [Zero R] [BEq R] [LawfulBEq R] {u : Unlawful n R}
    {m : CMvMonomial n} (h : m ∈ Lawful.fromUnlawful u) : m ∈ u :=
  (ExtTreeMap.mem_filter.mp h).1

/-- A monomial of a sum is a monomial of one of the summands. -/
private lemma mem_add_unlawful [Add R] {u₁ u₂ : Unlawful n R} {m : CMvMonomial n}
    (h : m ∈ u₁ + u₂) : m ∈ u₁ ∨ m ∈ u₂ := by
  by_contra hc
  rw [not_or] at hc
  have hnone := ExtTreeMap.mergeWith_of_not_mem (f := fun _ c₁ c₂ => c₁ + c₂) hc.1 hc.2
  rw [ExtTreeMap.mem_iff_isSome_getElem?] at h
  rw [Unlawful.grind_add_skip, hnone] at h
  exact Bool.false_ne_true h

/-- The only monomial of a single term is its own. -/
private lemma mem_singleton_unlawful {k m : CMvMonomial n} {v : R}
    (h : m ∈ ({(k, v)} : Unlawful n R)) : m = k := by
  rw [ExtTreeMap.singleton_eq_insert, ExtTreeMap.mem_insert] at h
  rcases h with h | h
  · exact (Std.LawfulEqCmp.eq_of_compare h).symm
  · exact absurd h ExtTreeMap.not_mem_empty

/-- An entry of `u.toList` has its monomial in `u`. -/
private lemma mem_of_mem_toList {u : Unlawful n R} {b : CMvMonomial n × R}
    (h : b ∈ u.toList) : b.1 ∈ u := by
  rw [ExtTreeMap.mem_toList_iff_getElem?_eq_some] at h
  rw [ExtTreeMap.mem_iff_isSome_getElem?, h]
  rfl

/-- A predicate preserved by every step of a left fold holds for the result. -/
private lemma foldl_induction {α β : Type*} (P : α → Prop) (f : α → β → α) :
    ∀ (l : List β) (init : α), P init → (∀ a, P a → ∀ b ∈ l, P (f a b)) → P (l.foldl f init)
  | [], _, h0, _ => h0
  | b :: l, init, h0, hs =>
      foldl_induction P f l (f init b) (hs init h0 b List.mem_cons_self)
        (fun a ha b' hb' => hs a ha b' (List.mem_cons_of_mem _ hb'))

/-- Multiplying monomials adds their exponents. -/
private lemma degreeOf_add_monomial (m₁ m₂ : CMvMonomial n) (i : Fin n) :
    (m₁ + m₂).degreeOf i = m₁.degreeOf i + m₂.degreeOf i := by
  simp only [CMvMonomial.degreeOf, Vector.get_eq_getElem]
  exact CMvMonomial.getElem_add (m₁ := m₁) (m₂ := m₂) i i.isLt

/-! ### Degree bounds -/

/-- A constant has degree `0` in every variable. -/
@[simp]
lemma degreeOf_C [Zero R] [BEq R] [LawfulBEq R] (c : R) (i : Fin n) :
    (CMvPolynomial.C c : CMvPolynomial n R).degreeOf i = 0 := by
  refine Nat.le_zero.mp (degreeOf_le_iff_forall_mem.mpr fun m hm => ?_)
  change m ∈ Unlawful.C c at hm
  unfold Unlawful.C at hm
  split_ifs at hm with hc
  · exact absurd hm ExtTreeMap.not_mem_empty
  · simp only [Unlawful.ofList, MonoR.C, ExtTreeMap.ofList_singleton, ExtTreeMap.mem_insert,
      LawfulEqCmp.compare_eq_iff_eq, ExtTreeMap.not_mem_empty, or_false] at hm
    subst hm
    simp only [CMvMonomial.degreeOf, CMvMonomial.zero, Vector.get_replicate, Std.le_refl]

/-- The variable `X j` has degree `1` in variable `j` and degree `0` in every other variable. -/
lemma degreeOf_X [Zero R] [One R] [NeZero (1 : R)] [BEq R] [LawfulBEq R] (i j : Fin n) :
    (CMvPolynomial.X j : CMvPolynomial n R).degreeOf i = if i = j then 1 else 0 := by
  let mono : CMvMonomial n := Vector.ofFn (fun k => if k = j then 1 else 0)
  have hdeg : mono.degreeOf i = if i = j then 1 else 0 := by
    simp only [CMvMonomial.degreeOf, Vector.get_ofFn, mono]
  have hsub : ∀ m ∈ (CMvPolynomial.X j : CMvPolynomial n R), m = mono := by
    intro m hm
    have := mem_of_mem_fromUnlawful hm
    simp only [Unlawful.ofList, ExtTreeMap.mem_ofList, List.map_cons, List.map_nil,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at this
    exact this
  have hget : (CMvPolynomial.X j : CMvPolynomial n R).1[mono]?.getD 0 = 1 := by
    unfold CMvPolynomial.X Lawful.fromUnlawful
    erw [Unlawful.filter_get]
    erw [ExtTreeMap.getElem?_ofList_of_mem (k := mono) (k_eq := compare_self) (v := (1 : R))
      (mem := List.mem_singleton_self _) (distinct := by
        simp only [LawfulEqCmp.compare_eq_iff_eq, List.pairwise_cons, List.not_mem_nil,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self])]
    rfl
  have hmem : mono ∈ (CMvPolynomial.X j : CMvPolynomial n R) := by
    by_contra h
    rw [ExtTreeMap.getElem?_eq_none h] at hget
    exact one_ne_zero hget.symm
  refine _root_.le_antisymm (degreeOf_le_iff_forall_mem.mpr fun m hm => (hsub m hm) ▸ hdeg.le) ?_
  rw [← hdeg]
  exact degreeOf_le_of_mem hmem

/-- The degree of a sum in variable `i` is at most the larger of the two degrees. -/
lemma degreeOf_add_le [Zero R] [Add R] [BEq R] [LawfulBEq R] (i : Fin n)
    (p q : CMvPolynomial n R) :
    (p + q).degreeOf i ≤ max (p.degreeOf i) (q.degreeOf i) := by
  refine degreeOf_le_iff_forall_mem.mpr fun m hm => ?_
  rcases mem_add_unlawful (mem_of_mem_fromUnlawful hm) with h | h
  · exact (degreeOf_le_of_mem h).trans (le_max_left _ _)
  · exact (degreeOf_le_of_mem h).trans (le_max_right _ _)

/-- The degree of a product in variable `i` is at most the sum of the two degrees. -/
lemma degreeOf_mul_le [Zero R] [Add R] [Mul R] [BEq R] [LawfulBEq R] (i : Fin n)
    (p q : CMvPolynomial n R) :
    (p * q).degreeOf i ≤ p.degreeOf i + q.degreeOf i := by
  let P : Unlawful n R → Prop := fun u => ∀ m ∈ u, m.degreeOf i ≤ p.degreeOf i + q.degreeOf i
  have h0 : P 0 := fun m hm => absurd hm Unlawful.not_mem_zero
  have hadd : ∀ u₁ u₂, P u₁ → P u₂ → P (u₁ + u₂) := fun u₁ u₂ h₁ h₂ m hm =>
    (mem_add_unlawful hm).elim (h₁ m) (h₂ m)
  have hmul : P (p.1 * q.1) := by
    change P (Unlawful.mul p.1 q.1)
    unfold Unlawful.mul
    rw [ExtTreeMap.foldl_eq_foldl_toList]
    refine foldl_induction P _ _ _ h0 fun a ha b hb => hadd _ _ ha ?_
    rw [ExtTreeMap.foldl_eq_foldl_toList]
    refine foldl_induction P _ _ _ h0 fun a' ha' b' hb' => hadd _ _ ha' ?_
    intro m hm
    rw [mem_singleton_unlawful hm, degreeOf_add_monomial]
    exact Nat.add_le_add (degreeOf_le_of_mem (mem_of_mem_toList hb))
      (degreeOf_le_of_mem (mem_of_mem_toList hb'))
  exact degreeOf_le_iff_forall_mem.mpr fun m hm => hmul m (mem_of_mem_fromUnlawful hm)

/-- The degree of `p ^ k` in variable `i` is at most `k` times the degree of `p`. -/
lemma degreeOf_pow_le [Zero R] [Add R] [Mul R] [NatCast R] [BEq R] [LawfulBEq R] (i : Fin n)
    (p : CMvPolynomial n R) (k : ℕ) :
    (p ^ k).degreeOf i ≤ k * p.degreeOf i := by
  induction k with
  | zero =>
      rw [Nat.zero_mul]
      exact (degreeOf_C (n := n) ((1 : ℕ) : R) i).le
  | succ k ih =>
      change (p ^ k * p).degreeOf i ≤ _
      exact (degreeOf_mul_le i (p ^ k) p).trans
        (by rw [Nat.succ_mul]; exact Nat.add_le_add_right ih _)

end DegreeOf

attribute [grind =] mem_vars_iff_degreeOf_pos
attribute [grind =] degreeOf_zero degrees_zero vars_zero degrees_one

end CPoly
