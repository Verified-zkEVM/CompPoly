/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cody Gunton
-/
module

public import CompPoly.Multivariate.Operations
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Partial evaluation of the first variable of a `CMvPolynomial`

`partialEvalFirst a p` fixes variable `0` of a multivariate computable
polynomial to a scalar value, together with its evaluation lemma and the
per-variable degree-bound lemmas.

## Ring structure

`partialEvalFirstHom a` bundles `partialEvalFirst a` as a ring homomorphism. It is
`eval₂Hom CHom (Fin.cons (C a) X)`, and `partialEvalFirstHom_apply` shows that it agrees with
`partialEvalFirst a`, which stays the computable `bind₁` substitution. The lemmas
`partialEvalFirst_zero`, `partialEvalFirst_one`, `partialEvalFirst_add`, `partialEvalFirst_mul`,
`partialEvalFirst_neg` and `partialEvalFirst_sub` are `map_*` of this homomorphism. A
homomorphism keeps these lemmas valid if `bind₁` changes, and gives the rest of the `map_*` API
(`map_pow`, `map_sum`, `map_prod`) through `partialEvalFirstHom_apply`. It is a ring
homomorphism rather than an algebra homomorphism because the `Algebra R (CMvPolynomial n R)`
instance is noncomputable, while `eval₂Hom` and `CHom` are computable.
-/

@[expose] public section

namespace CPoly

namespace CMvPolynomial

variable {n : ℕ} {R : Type*} [CommSemiring R] [BEq R] [LawfulBEq R]

omit [BEq R] [LawfulBEq R] in
private lemma partialEvalFirst_subst_degreeOf_le [Nontrivial R] (a : R)
    (i : Fin n) (j : Fin (n + 1)) :
    MvPolynomial.degreeOf i
      (Fin.cases (MvPolynomial.C a) (fun k : Fin n => MvPolynomial.X k) j :
        MvPolynomial (Fin n) R) ≤ if j = i.succ then 1 else 0 := by
  cases j using Fin.cases with
  | zero =>
      simp only [Fin.cases_zero, MvPolynomial.degreeOf_C, zero_le]
  | succ j =>
      by_cases h : j = i
      · subst h
        simp only [Fin.cases_succ, MvPolynomial.degreeOf_X_self, ↓reduceIte, Std.le_refl]
      · have hsucc : Fin.succ j ≠ i.succ := by
          intro h'
          exact h (Fin.succ_inj.mp h')
        have hi_ne_j : i ≠ j := fun hij => h hij.symm
        simp only [Fin.cases_succ, MvPolynomial.degreeOf_X, hi_ne_j, ↓reduceIte, hsucc,
          Std.le_refl]

omit [BEq R] [LawfulBEq R] in
private lemma partialEvalFirst_eval₂_monomial_degreeOf_le [Nontrivial R] {deg : ℕ}
    (a : R) (i : Fin n) (s : Fin (n + 1) →₀ ℕ) (c : R)
    (hs : s i.succ ≤ deg) :
    MvPolynomial.degreeOf i
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun j : Fin (n + 1) =>
          Fin.cases (MvPolynomial.C a) (fun k : Fin n => MvPolynomial.X k) j)
        (MvPolynomial.monomial s c) : MvPolynomial (Fin n) R) ≤ deg := by
  rw [MvPolynomial.eval₂_monomial]
  refine (MvPolynomial.degreeOf_C_mul_le _ i c).trans ?_
  rw [Finsupp.prod]
  refine (MvPolynomial.degreeOf_prod_le i s.support
    (fun j => (Fin.cases (MvPolynomial.C a) (fun k : Fin n => MvPolynomial.X k) j :
      MvPolynomial (Fin n) R) ^ s j)).trans ?_
  calc
    (∑ x ∈ s.support,
        MvPolynomial.degreeOf i
          ((Fin.cases (MvPolynomial.C a) (fun k : Fin n => MvPolynomial.X k) x :
            MvPolynomial (Fin n) R) ^ s x))
        ≤ ∑ x ∈ s.support, s x * (if x = i.succ then 1 else 0) := by
          refine Finset.sum_le_sum ?_
          intro x hx
          exact (MvPolynomial.degreeOf_pow_le i
            (Fin.cases (MvPolynomial.C a) (fun k : Fin n => MvPolynomial.X k) x :
              MvPolynomial (Fin n) R) (s x)).trans
            (Nat.mul_le_mul_left _ (partialEvalFirst_subst_degreeOf_le a i x))
    _ ≤ s i.succ := by
          classical
          by_cases hi : i.succ ∈ s.support
          · rw [Finset.sum_eq_single i.succ]
            · simp only [↓reduceIte, mul_one, Std.le_refl]
            · intro x hx hne
              simp only [hne, ↓reduceIte, mul_zero]
            · intro hnot
              exact False.elim (hnot hi)
          · rw [Finset.sum_eq_zero]
            · simp only [zero_le]
            · intro x hx
              have hne : x ≠ i.succ := fun h => hi (h ▸ hx)
              simp only [hne, ↓reduceIte, mul_zero]
    _ ≤ deg := hs

omit [BEq R] [LawfulBEq R] in
private lemma partialEvalFirst_eval₂_degreeOf_le [Nontrivial R] {deg : ℕ}
    (a : R) (i : Fin n) (p : MvPolynomial (Fin (n + 1)) R)
    (hDeg : ∀ s ∈ p.support, s i.succ ≤ deg) :
    MvPolynomial.degreeOf i
      (MvPolynomial.eval₂ MvPolynomial.C
        (fun j : Fin (n + 1) =>
          Fin.cases (MvPolynomial.C a) (fun k : Fin n => MvPolynomial.X k) j)
        p : MvPolynomial (Fin n) R) ≤ deg := by
  rw [MvPolynomial.eval₂_eq]
  refine (MvPolynomial.degreeOf_sum_le i p.support
    (fun s => MvPolynomial.C (p.coeff s) *
      ∏ x ∈ s.support,
        (Fin.cases (MvPolynomial.C a) (fun k : Fin n => MvPolynomial.X k) x :
          MvPolynomial (Fin n) R) ^ s x)).trans ?_
  apply Finset.sup_le
  intro s hs
  simpa only [MvPolynomial.eval₂_monomial, Finsupp.prod] using
    partialEvalFirst_eval₂_monomial_degreeOf_le (n := n) (R := R)
      (deg := deg) a i s (p.coeff s) (hDeg s hs)

/-! ## Core operation -/

/-- Fix variable 0 of a multivariate polynomial to a scalar value `a`. -/
def partialEvalFirst (a : R) (p : CMvPolynomial (n + 1) R) : CMvPolynomial n R :=
  bind₁ (Fin.cons (C a) X) p

/-- `partialEvalFirst a` bundled as a ring homomorphism. -/
def partialEvalFirstHom (a : R) : CMvPolynomial (n + 1) R →+* CMvPolynomial n R :=
  eval₂Hom CHom (Fin.cons (C a) X)

/-- The ring homomorphism `partialEvalFirstHom a` computes `partialEvalFirst a`.

It has low `simp` priority, following the Mathlib library note «hom simp lemma priority».
`simp` then first applies `map_pow`, `map_sum` and the other `map_*` lemmas to
`partialEvalFirstHom a`, and only then unfolds it to `partialEvalFirst a`. -/
@[simp low]
theorem partialEvalFirstHom_apply (a : R) (p : CMvPolynomial (n + 1) R) :
    partialEvalFirstHom a p = partialEvalFirst a p := by
  rw [partialEvalFirst, bind₁_eq_aeval]
  rfl

/-! ## Action on ring operations and generators -/

/-- Fixing variable `0` sends `0` to `0`. -/
@[simp]
theorem partialEvalFirst_zero (a : R) :
    partialEvalFirst a (0 : CMvPolynomial (n + 1) R) = 0 := by
  rw [← partialEvalFirstHom_apply, _root_.map_zero]

/-- Fixing variable `0` sends `1` to `1`. -/
@[simp]
theorem partialEvalFirst_one (a : R) :
    partialEvalFirst a (1 : CMvPolynomial (n + 1) R) = 1 := by
  rw [← partialEvalFirstHom_apply, _root_.map_one]

/-- Fixing variable `0` commutes with addition. -/
@[simp]
theorem partialEvalFirst_add (a : R) (p q : CMvPolynomial (n + 1) R) :
    partialEvalFirst a (p + q) = partialEvalFirst a p + partialEvalFirst a q := by
  simp only [← partialEvalFirstHom_apply, _root_.map_add]

/-- Fixing variable `0` commutes with multiplication. -/
@[simp]
theorem partialEvalFirst_mul (a : R) (p q : CMvPolynomial (n + 1) R) :
    partialEvalFirst a (p * q) = partialEvalFirst a p * partialEvalFirst a q := by
  simp only [← partialEvalFirstHom_apply, _root_.map_mul]

/-- Fixing variable `0` leaves a constant unchanged. -/
@[simp]
theorem partialEvalFirst_C (a c : R) :
    partialEvalFirst a (C c : CMvPolynomial (n + 1) R) = C c := by
  rw [partialEvalFirst, bind₁_C]

/-- Fixing variable `0` to `a` turns `X 0` into the constant `a`. -/
@[simp]
theorem partialEvalFirst_X_zero (a : R) :
    partialEvalFirst a (X 0 : CMvPolynomial (n + 1) R) = C a := by
  rw [partialEvalFirst, bind₁_X, Fin.cons_zero]

/-- Fixing variable `0` shifts every other variable down by one. -/
@[simp]
theorem partialEvalFirst_X_succ (a : R) (j : Fin n) :
    partialEvalFirst a (X j.succ : CMvPolynomial (n + 1) R) = X j := by
  rw [partialEvalFirst, bind₁_X, Fin.cons_succ]

section CommRing

variable {R : Type*} [CommRing R] [BEq R] [LawfulBEq R]

/-- Fixing variable `0` commutes with negation. -/
@[simp]
theorem partialEvalFirst_neg (a : R) (p : CMvPolynomial (n + 1) R) :
    partialEvalFirst a (-p) = -partialEvalFirst a p := by
  simp only [← partialEvalFirstHom_apply, _root_.map_neg]

/-- Fixing variable `0` commutes with subtraction. -/
@[simp]
theorem partialEvalFirst_sub (a : R) (p q : CMvPolynomial (n + 1) R) :
    partialEvalFirst a (p - q) = partialEvalFirst a p - partialEvalFirst a q := by
  simp only [← partialEvalFirstHom_apply, _root_.map_sub]

end CommRing

/-! ## Evaluation lemma -/

/-- `partialEvalFirst a p` correctly implements partial evaluation. -/
theorem partialEvalFirst_eval (a : R) (p : CMvPolynomial (n + 1) R) (v : Fin n → R) :
    (partialEvalFirst a p).eval v = p.eval (Fin.cons a v) := by
  unfold partialEvalFirst
  rw [eval_equiv, fromCMvPolynomial_bind₁]
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id R := by
    ext r
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval_C, RingHom.id_apply]
  have hv :
      (⇑(MvPolynomial.eval v) ∘
          fun i => fromCMvPolynomial
            (((Fin.cons (CMvPolynomial.C (n := n) a)
              (fun i : Fin n => CMvPolynomial.X (R := R) i)) :
                Fin (n + 1) → CMvPolynomial n R) i)) =
        Fin.cons a v := by
    funext i
    cases i using Fin.cases with
    | zero => simp only [Function.comp_apply, Fin.cons_zero, fromCMvPolynomial_C,
        MvPolynomial.eval_C]
    | succ i => simp only [Function.comp_apply, Fin.cons_succ, fromCMvPolynomial_X,
        MvPolynomial.eval_X]
  rw [hc, hv]
  exact (eval_equiv (p := p) (vals := Fin.cons a v)).symm

/-! ## Degree preservation -/

/-- `partialEvalFirst` preserves degree bounds for each remaining variable. -/
theorem partialEvalFirst_degreeOf_le [Nontrivial R] {deg : ℕ} (a : R)
    (i : Fin n) (p : CMvPolynomial (n + 1) R)
    (hDeg : ∀ mono ∈ Lawful.monomials p, mono.degreeOf i.succ ≤ deg) :
    ∀ mono ∈ Lawful.monomials (partialEvalFirst a p), mono.degreeOf i ≤ deg := by
  intro mono hmono
  have hSupport :
      ∀ s ∈ (fromCMvPolynomial p).support, s i.succ ≤ deg := by
    apply MvPolynomial.degreeOf_le_iff.mp
    have hdegree := congrFun (degreeOf_equiv (p := p) (S := R)) i.succ
    rw [← hdegree]
    unfold CMvPolynomial.degreeOf
    apply Finset.sup_le
    intro mono hmono
    exact hDeg mono (by simpa using hmono)
  have hEval :
      MvPolynomial.degreeOf i (fromCMvPolynomial (partialEvalFirst a p)) ≤ deg := by
    unfold partialEvalFirst
    rw [fromCMvPolynomial_bind₁]
    have hvars :
        (fun i : Fin (n + 1) =>
            fromCMvPolynomial
              (((Fin.cons (CMvPolynomial.C (n := n) a)
                (fun i : Fin n => CMvPolynomial.X (R := R) i)) :
                  Fin (n + 1) → CMvPolynomial n R) i)) =
          (fun j : Fin (n + 1) =>
            Fin.cases (MvPolynomial.C a) (fun k : Fin n => MvPolynomial.X k) j) := by
      funext j
      cases j using Fin.cases with
      | zero => simp only [Fin.cons_zero, fromCMvPolynomial_C, Fin.cases_zero]
      | succ j => simp only [Fin.cons_succ, fromCMvPolynomial_X, Fin.cases_succ]
    rw [hvars]
    exact partialEvalFirst_eval₂_degreeOf_le (n := n) (R := R) a i
      (fromCMvPolynomial p) hSupport
  have hdegree := congrFun (degreeOf_equiv (p := partialEvalFirst a p) (S := R)) i
  rw [← hdegree] at hEval
  exact (Finset.le_sup (s := (Lawful.monomials (partialEvalFirst a p)).toFinset)
    (f := fun m => m.degreeOf i) (by simpa using hmono)).trans hEval

/-- Fixing variable `0` does not raise the degree of a remaining variable: the degree of
`partialEvalFirst a p` in variable `j` is at most the degree of `p` in variable `j.succ`. -/
theorem degreeOf_partialEvalFirst_le (a : R) (j : Fin n) (p : CMvPolynomial (n + 1) R) :
    (partialEvalFirst a p).degreeOf j ≤ p.degreeOf j.succ := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [congrFun (degreeOf_equiv (S := R) (p := partialEvalFirst a p)) j,
      Subsingleton.elim (fromCMvPolynomial (partialEvalFirst a p)) 0,
      MvPolynomial.degreeOf_zero]
    exact Nat.zero_le _
  · refine Finset.sup_le fun mono hmono => ?_
    refine partialEvalFirst_degreeOf_le a j p (fun mono' hmono' => ?_) mono
      (List.mem_toFinset.mp hmono)
    exact Finset.le_sup (f := fun m : CMvMonomial (n + 1) => m.degreeOf j.succ)
      (List.mem_toFinset.mpr hmono')

end CMvPolynomial

end CPoly
