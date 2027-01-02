/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tonerio
-/
module

public import CompPoly.Bivariate.GuruswamiSudan.Implementations
public import CompPoly.Bivariate.GuruswamiSudan.ParamSelection
public import Mathlib.Data.ZMod.Basic
public meta import CompPoly.Bivariate.GuruswamiSudan.ParamSelection
public meta import CompPoly.Bivariate.GuruswamiSudan.Root.Alekhnovich.Correctness
public meta import CompPoly.Bivariate.GuruswamiSudan.Root.RothRuckenstein.Correctness
public meta import Mathlib.Algebra.Field.ZMod

/-!
# Guruswami-Sudan Johnson Parameter Selection Tests

Executable and kernel-checked regression tests for `johnsonParamSelector` and `decodeAgreement`.
Covers multi-root list decoding beyond half the minimum distance, `k = 0`, `k = 1`, `e = 0`,
`n = 0`, `A > n`, duplicate field-root enumerations, and repeated evaluation abscissae.
-/

public meta section

namespace CompPolyTests

open CompPoly
open CompPoly.GuruswamiSudan

namespace GuruswamiSudan.ParamSelection

abbrev F7 := ZMod 7

instance : Fact (Nat.Prime 7) :=
  ⟨by decide⟩

/-- Deliberately includes duplicate elements `0` and `1` to exercise duplicate-free
output from `decodeAgreement` on top of Roth-Ruckenstein. -/
private def f7ElementsWithDups : Array F7 :=
  #[0, 1, 2, 3, 4, 5, 6, 0, 1]

private theorem f7ElementsWithDups_complete :
    ContainsAllFieldElements f7ElementsWithDups := by
  unfold ContainsAllFieldElements
    CPolynomial.Roots.FiniteField.ContainsAllFieldElements
  decide

private def f7FieldRoots : FieldRootContext F7 :=
  enumeratingFieldRootContext F7 f7ElementsWithDups f7ElementsWithDups_complete

private def f7DenseRothCtx : GSFilteredCoreContext F7 :=
  filteredCoreContextOfInterpRootContexts
    (denseInterpContext F7)
    (rothRuckensteinRootContext F7 f7FieldRoots)

private def f7DenseAlekhnovichCtx : GSFilteredCoreContext F7 :=
  filteredCoreContextOfInterpRootContexts
    (denseInterpContext F7)
    (alekhnovichRootContext F7 f7FieldRoots)

/-- Received word of length `n = 6` over `ZMod 7` agreeing with `p₁(X) = 0` on
`{0, 1, 2}` and with `p₂(X) = X + 1` on `{3, 4, 5}`. At `k = 2`, the unique-decoding
radius is `(6 - 2) / 2 = 2`, whereas `A = 3` (`e = 3`) satisfies `(2 - 1) * 6 < 3 ^ 2`
and requires multiplicity `s = 4`, weighted degree `D = 11`. -/
private def beyondUniqueWord : GSReceivedWord F7 :=
  ⟨#[(0, 0), (1, 0), (2, 0), (3, 4), (4, 5), (5, 6)]⟩

private def pZero : CPolynomial F7 := 0

private def pXPlusOne : CPolynomial F7 :=
  CPolynomial.C 1 + CPolynomial.monomial 1 1

-- Genuine beyond-half-distance list decoding (`s = 4, D = 11`): recovers both `0` and `X + 1`,
-- with no duplicates despite `f7ElementsWithDups` containing repeated field elements.
#guard johnsonParamSelector.choose 2 6 3 ==
  some { interp := { messageDegree := 2, multiplicity := 4, weightedDegreeBound := 11 },
         radius := 3 }

#guard (decodeAgreement f7DenseRothCtx johnsonParamSelector 2 3 beyondUniqueWord).size == 2
#guard (decodeAgreement f7DenseRothCtx johnsonParamSelector 2 3 beyondUniqueWord).contains pZero
#guard (decodeAgreement f7DenseRothCtx johnsonParamSelector 2 3 beyondUniqueWord).contains pXPlusOne

#guard (decodeAgreement f7DenseAlekhnovichCtx johnsonParamSelector 2 3 beyondUniqueWord).size == 2
#guard (decodeAgreement f7DenseAlekhnovichCtx johnsonParamSelector 2 3 beyondUniqueWord).contains
  pZero
#guard (decodeAgreement f7DenseAlekhnovichCtx johnsonParamSelector 2 3 beyondUniqueWord).contains
  pXPlusOne

-- Zero-degree code `k = 0`: recovers `[0]` when `0` has `>= A` matches, and `[]` otherwise.
#guard decodeAgreement f7DenseRothCtx johnsonParamSelector 0 3 beyondUniqueWord == #[pZero]
#guard decodeAgreement f7DenseRothCtx johnsonParamSelector 0 4 beyondUniqueWord == #[]

-- Constant-code case `k = 1`: recovers constant `0` at `A = 3`, and both `[0, 4]` on a 2-point tie.
#guard decodeAgreement f7DenseRothCtx johnsonParamSelector 1 3 beyondUniqueWord == #[pZero]
#guard (decodeAgreement f7DenseRothCtx johnsonParamSelector 1 1 ⟨#[(0, 0), (1, 4)]⟩).size == 2

-- Exact interpolation `e = 0` (`A = n`): raw `decode` inherits duplicate roots from
-- `f7ElementsWithDups`, whereas `decodeAgreement` deduplicates to `#[pXPlusOne]`.
private def exactLineWord : GSReceivedWord F7 :=
  ⟨#[(0, 1), (1, 2), (2, 3)]⟩

#guard 1 < (decode f7DenseRothCtx johnsonParamSelector 2 0 exactLineWord).size
#guard (decode f7DenseRothCtx johnsonParamSelector 2 0 exactLineWord).eraseDups == #[pXPlusOne]
#guard decodeAgreement f7DenseRothCtx johnsonParamSelector 2 3 exactLineWord == #[pXPlusOne]

-- Boundary refusals: `n = 0`, unconstrained `e >= n` (`A = 0`), and impossible agreement `A > n`.
#guard decode f7DenseRothCtx johnsonParamSelector 2 0 (⟨#[]⟩ : GSReceivedWord F7) == #[]
#guard decode f7DenseRothCtx johnsonParamSelector 1 2 ⟨#[(0, 1), (1, 2)]⟩ == #[]
#guard decodeAgreement f7DenseRothCtx johnsonParamSelector 2 7 beyondUniqueWord == #[]
#guard decodeAgreement f7DenseRothCtx johnsonParamSelector 1 1 (⟨#[]⟩ : GSReceivedWord F7) == #[]

end GuruswamiSudan.ParamSelection

end CompPolyTests

public section

namespace CompPolyTests.GuruswamiSudan.ParamSelectionProofs

open CompPoly
open CompPoly.GuruswamiSudan

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuous kernel theorem over `ZMod 7` confirming Johnson witness existence at
`(n = 6, k = 2, e = 3)` and demonstrating that repeated evaluation abscissae still admit
a valid interpolation witness (`Q(X, Y) = X` on `#[(0, 0), (0, 0)]`). -/
theorem johnson_selector_zmod7_and_repeated_abscissae :
    let w : GSReceivedWord (ZMod 7) :=
      ⟨#[(0, 0), (1, 0), (2, 0), (3, 4), (4, 5), (5, 6)]⟩
    let rep : Array (ZMod 7 × ZMod 7) := #[(0, 0), (0, 0)]
    DistinctXCoordinates w.points ∧
      (∃ Q : CBivariate (ZMod 7),
        ValidInterpolationWitness w.points (johnsonExecParams 2 6 3).interp Q) ∧
      ¬ DistinctXCoordinates rep ∧
      (∃ Q : CBivariate (ZMod 7),
        ValidInterpolationWitness rep (johnsonExecParams 2 2 0).interp Q) := by
  intro w rep
  refine ⟨by unfold DistinctXCoordinates; decide, ?_,
    by unfold DistinctXCoordinates; decide, ?_⟩
  · exact exists_validInterpolationWitness_johnsonExecParams
      w.points (k := 2) (e := 3) (by decide)
  · exact exists_validInterpolationWitness_johnsonExecParams
      rep (k := 2) (e := 0) (by decide)

/-- Public-boundary specialization to the production `koalaBearDenseRothContext`. -/
theorem koalaBear_decodeAgreement_iff
    {k A : Nat} {w : GSReceivedWord KoalaBear.Field}
    (hJ : (k - 1) * w.length < A ^ 2)
    (hdistinct : DistinctXCoordinates w.points)
    (p : CPolynomial KoalaBear.Field) :
    p ∈ (decodeAgreement koalaBearDenseRothContext johnsonParamSelector k A w).toList ↔
      degreeLt p k ∧ A ≤ matchingPointCount w.points p :=
  mem_decodeAgreement_johnsonParamSelector_iff koalaBearDenseRothContext hJ hdistinct p

end CompPolyTests.GuruswamiSudan.ParamSelectionProofs
