/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import CompPoly.Bivariate.GuruswamiSudan.Executable
public import CompPoly.Bivariate.GuruswamiSudan.Interpolation.Basic
import CompPoly.Bivariate.GuruswamiSudan.Interpolation.Correctness
import CompPoly.Bivariate.GuruswamiSudan.Interpolation.Dense.Correctness
import CompPoly.Bivariate.GuruswamiSudan.Root.Common.Lemmas
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Johnson-Radius Parameter Selection for Executable Guruswami-Sudan

This file defines an explicit parameter selector `johnsonParamSelector` for
`CompPoly.GuruswamiSudan.decode` and proves public-boundary soundness and completeness
below the Johnson bound `(k - 1) * w.length < (w.length - e) ^ 2`. It also provides an
agreement-threshold wrapper `decodeAgreement` with duplicate-free output and empty
return when `A > w.length`.

## Main definitions

* `CompPoly.GuruswamiSudan.GSExecParams.AdequateFor`: selector adequacy predicate
  packaging parameter alignment, witness existence, and the degree-versus-agreement
  inequality.
* `CompPoly.GuruswamiSudan.johnsonExecParams`: closed-form multiplicity and weighted
  degree bound achieving positive interpolation dimension slack below the Johnson bound.
* `CompPoly.GuruswamiSudan.johnsonParamSelector`: loop-free `GSParamSelector` firing
  whenever `(k - 1) * n < (n - e) ^ 2`.
* `CompPoly.GuruswamiSudan.decodeAgreement`: agreement-threshold public entry point
  returning a duplicate-free candidate array and `#[]` when `A > w.length`.

## Main statements

* `CompPoly.GuruswamiSudan.matchingPointCount_add_candidateMismatchCount`: exact
  partition of `points.size` into matching and mismatching packed coordinates.
* `CompPoly.GuruswamiSudan.two_mul_interpolationConstraints_size`: exact Hasse-constraint
  count `2 * (interpolationConstraints points s).size = points.size * (s * (s + 1))`.
* `CompPoly.GuruswamiSudan.staircase_le_two_mul_monomialsWeightedDegreeLE_size`:
  injective staircase lower bound
  `(D + 1) * (D + w + 1) ≤ 2 * w * (monomialsWeightedDegreeLE 1 w D).size` for `1 ≤ w`.
* `CompPoly.GuruswamiSudan.mem_decode_iff_of_adequate`: generic input-output equivalence
  for any `GSParamSelector` producing adequate parameters.
* `CompPoly.GuruswamiSudan.exists_validInterpolationWitness_johnsonExecParams`:
  unconditional existence of a `ValidInterpolationWitness` for `johnsonExecParams`.
* `CompPoly.GuruswamiSudan.mem_decode_johnsonParamSelector_iff`: exact input-output
  characterization of `decode ctx johnsonParamSelector k e w` below the Johnson bound.
* `CompPoly.GuruswamiSudan.mem_decodeAgreement_johnsonParamSelector_iff`: exact
  duplicate-free agreement characterization across all `k` and `A` with
  `(k - 1) * w.length < A ^ 2`, including `k = 0`, `k = 1`, and `A > w.length`.

## References

* [Guruswami, V., and Sudan, M., *Improved decoding of Reed-Solomon and
    algebraic-geometry codes*][GS99]
-/

public section

namespace CompPoly

namespace GuruswamiSudan

open CBivariate

/-! ### Packed agreement, deduplication, and Hasse-constraint counting -/

private theorem foldl_match_add_mismatch {F : Type*} [Semiring F] [BEq F]
    (p : CPolynomial F) :
    ∀ (xs : List (Prod F F)) (m c : Nat),
      xs.foldl
          (fun count point ↦
            if CPolynomial.eval point.1 p == point.2 then count + 1 else count)
          m +
        xs.foldl
          (fun count point ↦
            if CPolynomial.eval point.1 p == point.2 then count else count + 1)
          c =
        m + c + xs.length
  | [], m, c => by simp
  | point :: xs, m, c => by
      simp only [List.foldl_cons, List.length_cons]
      by_cases h : (CPolynomial.eval point.1 p == point.2) = true
      · simp only [h, ↓reduceIte]
        have ih := foldl_match_add_mismatch p xs (m + 1) c
        omega
      · have hf : (CPolynomial.eval point.1 p == point.2) = false :=
          Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have ih := foldl_match_add_mismatch p xs m (c + 1)
        omega

/-- Every packed evaluation pair contributes either one match or one mismatch. -/
theorem matchingPointCount_add_candidateMismatchCount {F : Type*} [Semiring F] [BEq F]
    (points : Array (Prod F F)) (p : CPolynomial F) :
    matchingPointCount points p + candidateMismatchCount points p = points.size := by
  unfold matchingPointCount candidateMismatchCount
  rw [← Array.foldl_toList, ← Array.foldl_toList, foldl_match_add_mismatch]
  simp

/-- The number of matching packed coordinates never exceeds `points.size`. -/
theorem matchingPointCount_le_size {F : Type*} [Semiring F] [BEq F]
    (points : Array (Prod F F)) (p : CPolynomial F) :
    matchingPointCount points p ≤ points.size := by
  have h := matchingPointCount_add_candidateMismatchCount points p
  omega

/-- The number of mismatching packed coordinates never exceeds `points.size`. -/
theorem candidateMismatchCount_le_size {F : Type*} [Semiring F] [BEq F]
    (points : Array (Prod F F)) (p : CPolynomial F) :
    candidateMismatchCount points p ≤ points.size := by
  have h := matchingPointCount_add_candidateMismatchCount points p
  omega

private theorem nodup_eraseDups_fold {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (out : Array α),
      out.toList.Nodup →
        (List.foldl (fun (acc : Array α) x ↦ if x ∈ acc then acc else acc.push x)
          out xs).toList.Nodup
  | [], _out, hout => hout
  | x :: xs, out, hout => by
      simp only [List.foldl_cons]
      by_cases hx : x ∈ out
      · rw [ite_eq_left hx]
        exact nodup_eraseDups_fold xs out hout
      · rw [ite_eq_right hx]
        apply nodup_eraseDups_fold xs (out.push x)
        have hnotmem : x ∉ out.toList := by simpa using hx
        rw [Array.toList_push, List.nodup_append]
        refine ⟨hout, List.nodup_singleton x, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton] at hb
        subst hb
        subst hab
        exact hnotmem ha

/-- Deduplicating an array via `Array.eraseDups` produces a duplicate-free list. -/
theorem nodup_toList_eraseDups {α : Type*} [BEq α] [LawfulBEq α] (xs : Array α) :
    xs.eraseDups.toList.Nodup := by
  unfold Array.eraseDups
  rcases xs with ⟨l⟩
  simpa using nodup_eraseDups_fold l #[] List.nodup_nil

private theorem foldl_range'_push_size {α : Type*} (g : Nat → α) :
    ∀ (len start : Nat) (acc : Array α),
      ((List.range' start len).foldl (fun c b ↦ c.push (g b)) acc).size =
        acc.size + len
  | 0, _start, acc => by simp
  | len + 1, start, acc => by
      rw [List.range'_succ, List.foldl_cons, foldl_range'_push_size g len (start + 1)]
      simp [Array.size_push]
      omega

private theorem two_mul_foldl_triangle_push_size {F : Type*} (point : Prod F F) (s : Nat) :
    ∀ (len start : Nat) (acc : Array (InterpolationConstraint F)),
      start + len = s →
        2 * ((List.range' start len).foldl
            (fun constraints a ↦
              (List.range' 0 (s - a)).foldl
                (fun constraints b ↦
                  constraints.push
                    ({ x := point.1, y := point.2, xOrder := a, yOrder := b } :
                      InterpolationConstraint F))
                constraints)
            acc).size =
          2 * acc.size + len * (len + 1)
  | 0, _start, acc, _h => by simp
  | len + 1, start, acc, h => by
      rw [List.range'_succ, List.foldl_cons]
      have hinner :
          ((List.range' 0 (s - start)).foldl
              (fun constraints b ↦
                constraints.push
                  ({ x := point.1, y := point.2, xOrder := start, yOrder := b } :
                    InterpolationConstraint F))
              acc).size = acc.size + (len + 1) := by
        rw [foldl_range'_push_size]
        omega
      rw [two_mul_foldl_triangle_push_size point s len (start + 1) _ (by omega), hinner]
      ring

private theorem two_mul_foldl_points_constraints_size {F : Type*} (s : Nat) :
    ∀ (xs : List (Prod F F)) (acc : Array (InterpolationConstraint F)),
      2 * (xs.foldl
          (fun constraints point ↦
            (List.range' 0 s).foldl
              (fun constraints a ↦
                (List.range' 0 (s - a)).foldl
                  (fun constraints b ↦
                    constraints.push
                      ({ x := point.1, y := point.2, xOrder := a, yOrder := b } :
                        InterpolationConstraint F))
                  constraints)
              constraints)
          acc).size =
        2 * acc.size + xs.length * (s * (s + 1))
  | [], acc => by simp
  | point :: xs, acc => by
      simp only [List.foldl_cons, List.length_cons]
      rw [two_mul_foldl_points_constraints_size s xs,
        two_mul_foldl_triangle_push_size point s s 0 acc (Nat.zero_add s)]
      ring

/-- Exact row count of `interpolationConstraints`: each packed point contributes
`s * (s + 1) / 2` local Hasse-derivative equations, preserving repeated abscissae. -/
theorem two_mul_interpolationConstraints_size {F : Type*}
    (points : Array (Prod F F)) (s : Nat) :
    2 * (interpolationConstraints points s).size = points.size * (s * (s + 1)) := by
  have hfold :
      interpolationConstraints points s =
        points.toList.foldl
          (fun constraints point ↦
            (List.range' 0 s).foldl
              (fun constraints a ↦
                (List.range' 0 (s - a)).foldl
                  (fun constraints b ↦
                    constraints.push
                      ({ x := point.1, y := point.2, xOrder := a, yOrder := b } :
                        InterpolationConstraint F))
                  constraints)
              constraints)
          #[] := by
    unfold interpolationConstraints
    simp
  rw [hfold, two_mul_foldl_points_constraints_size]
  simp

/-! ### Injective staircase lower bound on weighted-degree monomials -/

private theorem two_mul_sum_staircase (D w : Nat) :
    ∀ m : Nat, w * m ≤ D →
      2 * (∑ j ∈ Finset.range (m + 1), (D + 1 - w * j)) =
        (m + 1) * (2 * (D + 1) - w * m)
  | 0, _hm => by simp
  | m + 1, hm => by
      have hm' : w * m ≤ D := le_trans (Nat.mul_le_mul_left w (Nat.le_succ m)) hm
      rw [Finset.sum_range_succ, Nat.mul_add, two_mul_sum_staircase D w m hm']
      set U : Nat := D + 1 - w * (m + 1)
      have hw_succ : w * (m + 1) = w * m + w := Nat.mul_succ w m
      have hD1 : D + 1 = U + (w * m + w) := by
        dsimp [U]
        omega
      have hsub1 : 2 * (D + 1) - w * m = 2 * U + w * m + 2 * w := by omega
      have hsub2 : 2 * (D + 1) - (w * m + w) = 2 * U + (w * m + w) := by omega
      rw [hw_succ, hsub1, hsub2]
      ring

/-- For `1 ≤ w`, the `(1, w)`-weighted monomial basis up to `D` satisfies
`(D + 1) * (D + w + 1) ≤ 2 * w * (monomialsWeightedDegreeLE 1 w D).size`. -/
theorem staircase_le_two_mul_monomialsWeightedDegreeLE_size
    {w : Nat} (hw : 1 ≤ w) (D : Nat) :
    (D + 1) * (D + w + 1) ≤ 2 * w * (CBivariate.monomialsWeightedDegreeLE 1 w D).size := by
  classical
  let L : Nat := D / w
  let S : Finset ((_ : Nat) × Nat) :=
    (Finset.range (L + 1)).sigma fun j ↦ Finset.range (D + 1 - w * j)
  let T : Finset CBivariate.Monomial :=
    (CBivariate.monomialsWeightedDegreeLE 1 w D).toList.toFinset
  let emb : (_ : Nat) × Nat → CBivariate.Monomial :=
    fun p ↦ { xDegree := p.2, yDegree := p.1 }
  have hmaps : Set.MapsTo emb (S : Set ((_ : Nat) × Nat)) (T : Set CBivariate.Monomial) := by
    intro p hp
    rcases p with ⟨j, i⟩
    have hp' : j ∈ Finset.range (L + 1) ∧ i ∈ Finset.range (D + 1 - w * j) :=
      Finset.mem_sigma.mp hp
    have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)
    have hwL : w * L ≤ D := Nat.mul_div_le D w
    have hwj : w * j ≤ D := le_trans (Nat.mul_le_mul_left w hjL) hwL
    have hi : i ≤ D - w * j := by
      have hilt : i < D + 1 - w * j := Finset.mem_range.mp hp'.2
      omega
    have hjD : j < D + 1 := by
      have : L ≤ D := Nat.div_le_self D w
      omega
    have hiD : i < D + 1 := by omega
    have hdeg : 1 * i + w * j ≤ D := by omega
    change emb ⟨j, i⟩ ∈ T
    rw [List.mem_toFinset]
    unfold CBivariate.monomialsWeightedDegreeLE CBivariate.monomialGrid
    simp only [List.mem_filter, List.mem_flatMap, List.mem_map,
      List.mem_range, decide_eq_true_eq]
    exact ⟨⟨j, hjD, i, hiD, rfl⟩, hdeg⟩
  have hinj : Set.InjOn emb (S : Set ((_ : Nat) × Nat)) := by
    intro p _ q _ heq
    rcases p with ⟨j₁, i₁⟩
    rcases q with ⟨j₂, i₂⟩
    dsimp [emb] at heq
    cases heq
    rfl
  have hcard_le : S.card ≤ T.card := Finset.card_le_card_of_injOn emb hmaps hinj
  have hT_card : T.card = (CBivariate.monomialsWeightedDegreeLE 1 w D).size := by
    dsimp [T]
    rw [List.toFinset_card_of_nodup (CBivariate.monomialsWeightedDegreeLE_nodup 1 w D)]
    simp
  have hS_card : S.card = ∑ j ∈ Finset.range (L + 1), (D + 1 - w * j) := by
    dsimp [S]
    rw [Finset.card_sigma]
    simp
  have hsum : 2 * S.card = (L + 1) * (2 * (D + 1) - w * L) := by
    rw [hS_card]
    exact two_mul_sum_staircase D w L (Nat.mul_div_le D w)
  have h2w : 2 * w * S.card = (w * L + w) * (2 * (D + 1) - w * L) := by
    calc
      2 * w * S.card = w * (2 * S.card) := by ring
      _ = w * ((L + 1) * (2 * (D + 1) - w * L)) := by rw [hsum]
      _ = (w * L + w) * (2 * (D + 1) - w * L) := by ring
  let r : Nat := D % w
  have hr_lt : r < w := Nat.mod_lt D (by omega)
  have hdiv : w * L + r = D := Nat.div_add_mod D w
  set u : Nat := w - 1 - r
  have hw_eq : w = u + r + 1 := by
    dsimp [u]
    omega
  have hfac1 : w * L + w = D + 1 + u := by omega
  have hfac2 : 2 * (D + 1) - w * L = D + r + 2 := by omega
  have hprod : (D + 1) * (D + w + 1) ≤ (w * L + w) * (2 * (D + 1) - w * L) := by
    rw [hfac1, hfac2, hw_eq]
    nlinarith
  calc
    (D + 1) * (D + w + 1) ≤ (w * L + w) * (2 * (D + 1) - w * L) := hprod
    _ = 2 * w * S.card := h2w.symm
    _ ≤ 2 * w * T.card := Nat.mul_le_mul_left (2 * w) hcard_le
    _ = 2 * w * (CBivariate.monomialsWeightedDegreeLE 1 w D).size := by rw [hT_card]

/-! ### Generic `GSParamSelector` adequacy contract -/

/-- Semantic adequacy of executable Guruswami-Sudan parameters `params` for received
points `points`, message degree bound `k`, and mismatch budget `e`. -/
@[expose]
def GSExecParams.AdequateFor
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (params : GSExecParams) (points : Array (Prod F F)) (k e : Nat) : Prop :=
  params.interp.messageDegree = k ∧
    params.radius = e ∧
    (∃ Q : CBivariate F, ValidInterpolationWitness points params.interp Q) ∧
    ∀ p : CPolynomial F,
      candidateMismatchCount points p ≤ e →
        params.interp.weightedDegreeBound <
          params.interp.multiplicity * matchingPointCount points p

/-- When `selector.choose` returns `none`, `decode` returns the empty candidate array. -/
theorem decode_eq_empty_of_choose_eq_none
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) (selector : GSParamSelector)
    {k e : Nat} {w : GSReceivedWord F}
    (hnone : selector.choose k w.length e = none) :
    decode ctx selector k e w = #[] := by
  unfold decode
  rw [hnone]

/-- Soundness of `decode` whenever `selector.choose` selects parameters matching `(k, e)`. -/
theorem decode_sound_of_choose
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) (selector : GSParamSelector)
    {k e : Nat} {w : GSReceivedWord F} {params : GSExecParams}
    (hchoose : selector.choose k w.length e = some params)
    (hdeg_eq : params.interp.messageDegree = k)
    (hrad_eq : params.radius = e)
    {p : CPolynomial F}
    (hp : p ∈ (decode ctx selector k e w).toList) :
    degreeLt p k ∧ candidateMismatchCount w.points p ≤ e := by
  unfold decode at hp
  rw [hchoose] at hp
  rcases ctx.sound hp with ⟨_Q, _hvalid, hdeg, _hroot, hdist⟩
  rw [hdeg_eq] at hdeg
  rw [hrad_eq] at hdist
  exact ⟨hdeg, hdist⟩

/-- Any `GSParamSelector` returning adequate parameters at `(k, w.length, e)` gives an
exact decoder over distinct evaluation abscissae. -/
theorem mem_decode_iff_of_adequate
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) (selector : GSParamSelector)
    {k e : Nat} {w : GSReceivedWord F} {params : GSExecParams}
    (hchoose : selector.choose k w.length e = some params)
    (hadeq : params.AdequateFor w.points k e)
    (hdistinct : DistinctXCoordinates w.points)
    (p : CPolynomial F) :
    p ∈ (decode ctx selector k e w).toList ↔
      degreeLt p k ∧ candidateMismatchCount w.points p ≤ e := by
  rcases hadeq with ⟨hdeg_eq, hrad_eq, hwit, hineq⟩
  refine ⟨decode_sound_of_choose ctx selector hchoose hdeg_eq hrad_eq, ?_⟩
  rintro ⟨hdeg, herr⟩
  unfold decode
  rw [hchoose]
  unfold decodeWithParams
  apply ctx.complete
  · exact hwit
  · exact hdistinct
  · rwa [hdeg_eq]
  · exact hineq p herr
  · rw [hrad_eq, passesCandidateDistance_iff]
    exact herr

/-! ### Closed-form Johnson parameter selector and public-boundary completeness -/

/-- Closed-form Guruswami-Sudan parameters `(multiplicity, weightedDegreeBound, radius)`
for message degree bound `k`, block length `n`, and error budget `e`. -/
@[expose]
def johnsonExecParams (k n e : Nat) : GSExecParams :=
  if k ≤ 1 then
    { interp := { messageDegree := k, multiplicity := 1, weightedDegreeBound := 0 }
      radius := e }
  else
    let s := (k - 1) * e + 1
    { interp :=
        { messageDegree := k
          multiplicity := s
          weightedDegreeBound := s * (n - e) - 1 }
      radius := e }

/-- Executable `GSParamSelector` firing whenever the strict Johnson bound
`(k - 1) * n < (n - e) ^ 2` holds. -/
@[expose]
def johnsonParamSelector : GSParamSelector where
  choose k n e :=
    if (k - 1) * n < (n - e) ^ 2 then
      some (johnsonExecParams k n e)
    else
      none

@[simp]
theorem johnsonParamSelector_choose_of_johnson {k n e : Nat}
    (hJ : (k - 1) * n < (n - e) ^ 2) :
    johnsonParamSelector.choose k n e = some (johnsonExecParams k n e) := by
  unfold johnsonParamSelector
  simp [hJ]

@[simp]
theorem johnsonParamSelector_choose_eq_none_of_not_johnson {k n e : Nat}
    (hnot : ¬ (k - 1) * n < (n - e) ^ 2) :
    johnsonParamSelector.choose k n e = none := by
  unfold johnsonParamSelector
  simp [hnot]

/-- When `n ≤ e` (including `n = 0`), `(n - e) ^ 2 = 0` so `johnsonParamSelector`
returns `none`. -/
theorem johnsonParamSelector_choose_eq_none_of_le {k n e : Nat} (hle : n ≤ e) :
    johnsonParamSelector.choose k n e = none := by
  apply johnsonParamSelector_choose_eq_none_of_not_johnson
  have hsub : n - e = 0 := Nat.sub_eq_zero_of_le hle
  rw [hsub]
  norm_num

@[simp]
theorem johnsonExecParams_messageDegree (k n e : Nat) :
    (johnsonExecParams k n e).interp.messageDegree = k := by
  unfold johnsonExecParams
  split_ifs <;> rfl

@[simp]
theorem johnsonExecParams_radius (k n e : Nat) :
    (johnsonExecParams k n e).radius = e := by
  unfold johnsonExecParams
  split_ifs <;> rfl

/-- When `2 ≤ k` and `(k - 1) * points.size < (points.size - e) ^ 2`, the closed-form
parameters `johnsonExecParams` give strict positive interpolation dimension slack. -/
theorem hasInterpolationDimensionSlack_johnsonExecParams {F : Type*}
    (points : Array (Prod F F)) {k e : Nat}
    (hk2 : 2 ≤ k)
    (hJ : (k - 1) * points.size < (points.size - e) ^ 2) :
    HasInterpolationDimensionSlack points (johnsonExecParams k points.size e).interp := by
  set n : Nat := points.size
  set w : Nat := k - 1
  set A : Nat := n - e
  have hw : 1 ≤ w := by omega
  have hA_pos : 1 ≤ A := by
    by_contra hA0
    have hzero : A = 0 := by omega
    rw [hzero] at hJ
    norm_num at hJ
  have he : e ≤ n := by
    dsimp [A] at hA_pos
    omega
  have hk_not_le1 : ¬ k ≤ 1 := by omega
  have hparams :
      (johnsonExecParams k n e).interp =
        { messageDegree := k
          multiplicity := w * e + 1
          weightedDegreeBound := (w * e + 1) * A - 1 } := by
    unfold johnsonExecParams
    simp [hk_not_le1, w, A]
  unfold HasInterpolationDimensionSlack HasInterpolationDimensionSlackOnBasis
    interpolationMonomials
  rw [hparams]
  dsimp only [yWeight]
  change (interpolationConstraints points (w * e + 1)).size <
    (CBivariate.monomialsWeightedDegreeLE 1 w ((w * e + 1) * A - 1)).size
  set s : Nat := w * e + 1
  set D : Nat := s * A - 1
  have hs_pos : 1 ≤ s := by dsimp [s]; omega
  have hD1 : D + 1 = s * A := by
    dsimp [D]
    have : 1 ≤ s * A := Nat.mul_pos hs_pos hA_pos
    omega
  have hmon := staircase_le_two_mul_monomialsWeightedDegreeLE_size hw D
  rw [show D + w + 1 = D + 1 + w by omega, hD1] at hmon
  have hcon := two_mul_interpolationConstraints_size points s
  change 2 * (interpolationConstraints points s).size = n * (s * (s + 1)) at hcon
  have hn_eq : n = A + e := by omega
  have hJ' : w * (A + e) + 1 ≤ A ^ 2 := by
    rw [← hn_eq]
    omega
  have hstrict :
      2 * w * (interpolationConstraints points s).size < s * A * (s * A + w) := by
    have hmul_con :
        2 * w * (interpolationConstraints points s).size = w * n * (s * (s + 1)) := by
      calc
        2 * w * (interpolationConstraints points s).size =
            w * (2 * (interpolationConstraints points s).size) := by ring
        _ = w * (n * (s * (s + 1))) := by rw [hcon]
        _ = w * n * (s * (s + 1)) := by ring
    rw [hmul_con, hn_eq]
    have hs2J : s * s * (w * (A + e) + 1) ≤ s * s * A ^ 2 :=
      Nat.mul_le_mul_left (s * s) hJ'
    have hs_eq : s = w * e + 1 := rfl
    nlinarith [hs2J, hs_eq, hs_pos, hA_pos]
  have h2w_lt :
      2 * w * (interpolationConstraints points s).size <
        2 * w * (CBivariate.monomialsWeightedDegreeLE 1 w D).size :=
    lt_of_lt_of_le hstrict hmon
  exact Nat.lt_of_mul_lt_mul_left h2w_lt

/-- Below the Johnson bound, a valid bivariate Guruswami-Sudan interpolation witness
exists unconditionally for `johnsonExecParams` over every field `F`, even when evaluation
abscissae repeat. -/
theorem exists_validInterpolationWitness_johnsonExecParams
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (points : Array (Prod F F)) {k e : Nat}
    (hJ : (k - 1) * points.size < (points.size - e) ^ 2) :
    ∃ Q : CBivariate F,
      ValidInterpolationWitness points (johnsonExecParams k points.size e).interp Q := by
  by_cases hk1 : k ≤ 1
  · refine ⟨lowMessageDegreeInterpolation points
      (johnsonExecParams k points.size e).interp.multiplicity, ?_⟩
    apply lowMessageDegreeInterpolation_sound
    rw [johnsonExecParams_messageDegree]
    exact hk1
  · have hk2 : 2 ≤ k := by omega
    have hslack := hasInterpolationDimensionSlack_johnsonExecParams points hk2 hJ
    rcases denseInterpolate_exists_of_dimension_slack points
        (johnsonExecParams k points.size e).interp hslack with
      ⟨Q, hQ⟩
    exact ⟨Q, denseInterpolate_sound hQ⟩

/-- Any candidate polynomial `p` within mismatch radius `e` satisfies the strict
degree-versus-agreement inequality `weightedDegreeBound < multiplicity * matchingPointCount`. -/
theorem weightedDegreeBound_lt_mul_matchingPointCount_johnsonExecParams
    {F : Type*} [Semiring F] [BEq F]
    (points : Array (Prod F F)) (p : CPolynomial F) {k e : Nat}
    (hJ : (k - 1) * points.size < (points.size - e) ^ 2)
    (herr : candidateMismatchCount points p ≤ e) :
    (johnsonExecParams k points.size e).interp.weightedDegreeBound <
      (johnsonExecParams k points.size e).interp.multiplicity * matchingPointCount points p := by
  have hpart := matchingPointCount_add_candidateMismatchCount points p
  have hA_pos : 1 ≤ points.size - e := by
    by_contra h0
    have hzero : points.size - e = 0 := by omega
    rw [hzero] at hJ
    norm_num at hJ
  have hmatch_ge : points.size - e ≤ matchingPointCount points p := by omega
  unfold johnsonExecParams
  by_cases hk1 : k ≤ 1
  · simp only [hk1, ↓reduceIte, Nat.one_mul]
    omega
  · simp only [hk1, ↓reduceIte]
    set s : Nat := (k - 1) * e + 1
    have hs_pos : 1 ≤ s := by dsimp [s]; omega
    have hsA_pos : 1 ≤ s * (points.size - e) := Nat.mul_pos hs_pos hA_pos
    have hle : s * (points.size - e) ≤ s * matchingPointCount points p :=
      Nat.mul_le_mul_left s hmatch_ge
    omega

/-- Below the Johnson bound, `johnsonExecParams` satisfies `GSExecParams.AdequateFor`. -/
theorem adequateFor_johnsonExecParams
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (points : Array (Prod F F)) {k e : Nat}
    (hJ : (k - 1) * points.size < (points.size - e) ^ 2) :
    (johnsonExecParams k points.size e).AdequateFor points k e :=
  ⟨johnsonExecParams_messageDegree k points.size e,
    johnsonExecParams_radius k points.size e,
    exists_validInterpolationWitness_johnsonExecParams points hJ,
    fun p herr ↦
      weightedDegreeBound_lt_mul_matchingPointCount_johnsonExecParams points p hJ herr⟩

/-- Public-boundary soundness of `GuruswamiSudan.decode` with `johnsonParamSelector`. -/
theorem decode_johnsonParamSelector_sound
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) (k e : Nat) (w : GSReceivedWord F)
    {p : CPolynomial F}
    (hp : p ∈ (decode ctx johnsonParamSelector k e w).toList) :
    degreeLt p k ∧ candidateMismatchCount w.points p ≤ e := by
  by_cases hJ : (k - 1) * w.length < (w.length - e) ^ 2
  · exact decode_sound_of_choose ctx johnsonParamSelector
      (johnsonParamSelector_choose_of_johnson hJ)
      (johnsonExecParams_messageDegree k w.length e)
      (johnsonExecParams_radius k w.length e) hp
  · rw [decode_eq_empty_of_choose_eq_none ctx johnsonParamSelector
      (johnsonParamSelector_choose_eq_none_of_not_johnson hJ)] at hp
    simp at hp

/-- Public-boundary completeness of `GuruswamiSudan.decode` with `johnsonParamSelector`
across the entire Johnson region `(k - 1) * w.length < (w.length - e) ^ 2`. -/
theorem decode_johnsonParamSelector_complete
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) {k e : Nat} {w : GSReceivedWord F}
    (hJ : (k - 1) * w.length < (w.length - e) ^ 2)
    (hdistinct : DistinctXCoordinates w.points)
    {p : CPolynomial F}
    (hdeg : degreeLt p k)
    (herr : candidateMismatchCount w.points p ≤ e) :
    p ∈ (decode ctx johnsonParamSelector k e w).toList := by
  exact (mem_decode_iff_of_adequate ctx johnsonParamSelector
    (johnsonParamSelector_choose_of_johnson hJ)
    (adequateFor_johnsonExecParams w.points hJ) hdistinct p).mpr ⟨hdeg, herr⟩

/-- Exact input-output specification of `GuruswamiSudan.decode` with
`johnsonParamSelector` at the public boundary below the Johnson bound. -/
theorem mem_decode_johnsonParamSelector_iff
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) {k e : Nat} {w : GSReceivedWord F}
    (hJ : (k - 1) * w.length < (w.length - e) ^ 2)
    (hdistinct : DistinctXCoordinates w.points)
    (p : CPolynomial F) :
    p ∈ (decode ctx johnsonParamSelector k e w).toList ↔
      degreeLt p k ∧ candidateMismatchCount w.points p ≤ e :=
  mem_decode_iff_of_adequate ctx johnsonParamSelector
    (johnsonParamSelector_choose_of_johnson hJ)
    (adequateFor_johnsonExecParams w.points hJ) hdistinct p

/-! ### Agreement-threshold and duplicate-free public decoder -/

/-- Agreement-threshold public decoder returning a duplicate-free array of candidates
with at least `A` matching points, and returning `#[]` when `A > w.length`. -/
@[expose]
def decodeAgreement
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F)
    (selector : GSParamSelector)
    (k A : Nat)
    (w : GSReceivedWord F) :
    Array (CPolynomial F) :=
  if A ≤ w.length then
    (decode ctx selector k (w.length - A) w).eraseDups
  else
    #[]

/-- Impossible agreement `A > w.length` returns the empty candidate array. -/
@[simp]
theorem decodeAgreement_eq_empty_of_length_lt
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) (selector : GSParamSelector)
    {k A : Nat} {w : GSReceivedWord F} (hA : w.length < A) :
    decodeAgreement ctx selector k A w = #[] := by
  unfold decodeAgreement
  have hnot : ¬ A ≤ w.length := Nat.not_le_of_lt hA
  simp [hnot]

/-- Output of `decodeAgreement` never contains duplicate candidate polynomials. -/
theorem nodup_toList_decodeAgreement
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) (selector : GSParamSelector)
    (k A : Nat) (w : GSReceivedWord F) :
    (decodeAgreement ctx selector k A w).toList.Nodup := by
  unfold decodeAgreement
  split_ifs
  · exact nodup_toList_eraseDups _
  · exact List.nodup_nil

/-- Unconditional soundness of `decodeAgreement` with `johnsonParamSelector`. -/
theorem decodeAgreement_johnsonParamSelector_sound
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) (k A : Nat) (w : GSReceivedWord F)
    {p : CPolynomial F}
    (hp : p ∈ (decodeAgreement ctx johnsonParamSelector k A w).toList) :
    degreeLt p k ∧ A ≤ matchingPointCount w.points p := by
  unfold decodeAgreement at hp
  by_cases hAw : A ≤ w.length
  · simp only [hAw, ↓reduceIte] at hp
    have hp_raw : p ∈ (decode ctx johnsonParamSelector k (w.length - A) w).toList := by
      simpa using array_mem_of_mem_eraseDups (by simpa using hp)
    rcases decode_johnsonParamSelector_sound ctx k (w.length - A) w hp_raw with
      ⟨hdeg, herr⟩
    have hpart := matchingPointCount_add_candidateMismatchCount w.points p
    have hlen : w.points.size = w.length := rfl
    exact ⟨hdeg, by omega⟩
  · simp [hAw] at hp

/-- Exact duplicate-free agreement specification of `decodeAgreement` with
`johnsonParamSelector` across all `k` and `A` satisfying `(k - 1) * w.length < A ^ 2`,
including `k = 0`, `k = 1`, and impossible agreement `A > w.length`. -/
theorem mem_decodeAgreement_johnsonParamSelector_iff
    {F : Type*} [Field F] [BEq F] [LawfulBEq F] [DecidableEq F]
    (ctx : GSFilteredCoreContext F) {k A : Nat} {w : GSReceivedWord F}
    (hJ : (k - 1) * w.length < A ^ 2)
    (hdistinct : DistinctXCoordinates w.points)
    (p : CPolynomial F) :
    p ∈ (decodeAgreement ctx johnsonParamSelector k A w).toList ↔
      degreeLt p k ∧ A ≤ matchingPointCount w.points p := by
  refine ⟨decodeAgreement_johnsonParamSelector_sound ctx k A w, ?_⟩
  rintro ⟨hdeg, hmatch⟩
  have hle : matchingPointCount w.points p ≤ w.length :=
    matchingPointCount_le_size w.points p
  have hAw : A ≤ w.length := le_trans hmatch hle
  unfold decodeAgreement
  simp only [hAw, ↓reduceIte]
  have hJ_err : (k - 1) * w.length < (w.length - (w.length - A)) ^ 2 := by
    rwa [Nat.sub_sub_self hAw]
  have hpart := matchingPointCount_add_candidateMismatchCount w.points p
  have hlen : w.points.size = w.length := rfl
  have herr : candidateMismatchCount w.points p ≤ w.length - A := by omega
  have hmem := decode_johnsonParamSelector_complete ctx hJ_err hdistinct hdeg herr
  simpa using array_mem_eraseDups_of_mem (by simpa using hmem)

end GuruswamiSudan

end CompPoly
