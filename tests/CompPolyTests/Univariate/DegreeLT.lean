/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Univariate.DegreeLT
public meta import Mathlib.Algebra.Field.ZMod
public import CompPoly.Univariate.DegreeLT
import all CompPoly.Univariate.DegreeLT
import all CompPoly.Univariate.Basic
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests: polynomials of bounded degree

Checks of `DegreeLT.interpolate` and `DegreeLT.divByMonic` over `ZMod 7` and `ℚ`. Each expected
polynomial is computed by hand from the inputs: an interpolant is checked against the polynomial
whose values were interpolated, and a quotient against the factorization of the dividend.

The division checks cover cutoff zero, divisors of degree at least the cutoff, and `q = 1`. The
interpolation checks cover the empty index set, a proper subset of the nodes, and values of lower
degree than the cutoff.

`#guard` runs the compiled interpolation and division. The `decide +kernel` checks reduce the
monic tests, the cutoffs, the memberships and the empty interpolant in the kernel. They need the
private scope of `Basic` and `DegreeLT`, which the `import all` lines bring in.
-/

public meta section

namespace CompPolyTests
namespace DegreeLTTest

open CompPoly CompPoly.CPolynomial

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev F : Type := ZMod 7

/-! ### The carrier -/

example : DegreeLT F 3 = ↥(degreeLT (R := F) 3) := rfl
example : AddCommMonoid (DegreeLT F 3) := inferInstance
example : Module F (DegreeLT F 3) := inferInstance
example : Fintype (DegreeLT F 2) := inferInstance
-- Over `ZMod 7` there are `7 ^ 2` polynomials of degree less than `2`, and one of degree below `0`.
example : Fintype.card (DegreeLT F 2) = 49 := by decide
example : Fintype.card (DegreeLT F 0) = 1 := by decide

/-! ### Interpolation over `ZMod 7` -/

/-- The nodes `0, 1, 2`. -/
private def nodes : Fin 3 → F := ![0, 1, 2]

private theorem nodes_injOn (s : Finset (Fin 3)) : Set.InjOn nodes s :=
  (show Function.Injective nodes by decide).injOn

-- `3X² + 2X + 5` takes the values `5, 3, 0` at `0, 1, 2` in `ZMod 7`.
private def interp₁ : DegreeLT F 3 :=
  DegreeLT.interpolate Finset.univ nodes (nodes_injOn _) ![5, 3, 0]

#guard interp₁.1 == ofArray #[5, 2, 3]
-- `3 · 3² + 2 · 3 + 5 = 38 = 3` in `ZMod 7`.
#guard interp₁.1.eval 3 == 3
#guard (List.finRange 3).all fun i => interp₁.1.eval (nodes i) == ![5, 3, 0] i

-- `2X + 1` takes the values `1, 3, 5`. The interpolant has degree one, below the cutoff three.
#guard (DegreeLT.interpolate Finset.univ nodes (nodes_injOn _) ![1, 3, 5]).1 == ofArray #[1, 2]

-- On the nodes `0` and `2`, the line through `(0, 5)` and `(2, 0)` is `X + 5`, since `2 = -5`.
private def interpPair : DegreeLT F 2 :=
  DegreeLT.interpolate {0, 2} nodes (nodes_injOn _) ![5, 3, 0]

#guard interpPair.1 == ofArray #[5, 1]

-- On the empty index set the interpolant is zero, in the carrier of cutoff zero.
private def interpEmpty : DegreeLT F 0 :=
  DegreeLT.interpolate ∅ nodes (nodes_injOn _) ![5, 3, 0]

#guard interpEmpty.1 == 0

/-! ### Interpolation over `ℚ` -/

/-- The nodes `1, -1, 2`, not in increasing order. -/
private def qNodes : Fin 3 → ℚ := ![1, -1, 2]

private theorem qNodes_injOn : Set.InjOn qNodes (Finset.univ : Finset (Fin 3)) :=
  (show Function.Injective qNodes by decide).injOn

-- `X² - 1` takes the values `0, 0, 3` at `1, -1, 2`.
private def qInterp : DegreeLT ℚ 3 :=
  DegreeLT.interpolate Finset.univ qNodes qNodes_injOn ![0, 0, 3]

#guard qInterp.1 == ofArray #[-1, 0, 1]
-- `(1/2)² - 1 = -3/4`.
#guard qInterp.1.eval (1 / 2) == -3 / 4

example : (DegreeLT.interpolate ∅ qNodes (by simp) ![0, 0, 3]).1 = 0 := by decide +kernel

/-! ### Division by a monic polynomial over `ZMod 7` -/

-- `X³ - 1` and `X - 1`, with `-1 = 6` in `ZMod 7`.
private def cubeMinusOne : DegreeLT F 4 := ofFnEquiv 4 ![6, 0, 0, 1]
private def xMinusOne : CPolynomial F := ofArray #[6, 1]

private theorem xMinusOne_monic : xMinusOne.monic := by decide +kernel
private theorem natDegree_xMinusOne : xMinusOne.natDegree = 1 := by decide +kernel

-- `X³ - 1 = (X - 1)(X² + X + 1)`, so the quotient is `X² + X + 1`, of degree less than `4 - 1`.
-- The ascription checks the return cutoff `4 - xMinusOne.natDegree`.
private def quot₁ : DegreeLT F (4 - xMinusOne.natDegree) :=
  cubeMinusOne.divByMonic xMinusOne xMinusOne_monic

-- The same quotient lies at cutoff `3`.
example : quot₁.1 ∈ degreeLT (R := F) 3 := by
  rw [show 3 = 4 - xMinusOne.natDegree by rw [natDegree_xMinusOne]]
  exact quot₁.2

-- `castLE` moves the quotient to the named cutoff `3`, with the same polynomial.
private def quot₁At3 : DegreeLT F 3 :=
  quot₁.castLE (by have := natDegree_xMinusOne; omega)

#guard quot₁.1 == ofArray #[1, 1, 1]
#guard quot₁At3.1 == ofArray #[1, 1, 1]

-- `X³ + 2X + 5 = X · (X² + 1) + (X + 5)`, so the quotient is `X`, of degree less than `4 - 2`.
private def xCubePlus : DegreeLT F 4 := ofFnEquiv 4 ![5, 2, 0, 1]
private def xSqPlusOne : CPolynomial F := ofArray #[1, 0, 1]

private theorem xSqPlusOne_monic : xSqPlusOne.monic := by decide +kernel
private theorem natDegree_xSqPlusOne : xSqPlusOne.natDegree = 2 := by decide +kernel

private def quot₂ : DegreeLT F (4 - xSqPlusOne.natDegree) :=
  xCubePlus.divByMonic xSqPlusOne xSqPlusOne_monic

#guard quot₂.1 == ofArray #[0, 1]

-- A cutoff above the degree: `X³ - 1` in the carrier of cutoff six gives a quotient of cutoff five.
private def cubeMinusOneWide : DegreeLT F 6 := ofFnEquiv 6 ![6, 0, 0, 1, 0, 0]

private def quotWide : DegreeLT F (6 - xMinusOne.natDegree) :=
  cubeMinusOneWide.divByMonic xMinusOne xMinusOne_monic

example : DegreeLT F (6 - xMinusOne.natDegree) = DegreeLT F 5 := by rw [natDegree_xMinusOne]
#guard quotWide.1 == ofArray #[1, 1, 1]

-- Divisor degree equal to the cutoff: `2X + 3` has degree less than `2`, and `X² + 1` has degree
-- `2`. The quotient is zero, in the carrier of cutoff zero.
private def linear : DegreeLT F 2 := ofFnEquiv 2 ![3, 2]

private def quotEq : DegreeLT F (2 - xSqPlusOne.natDegree) :=
  linear.divByMonic xSqPlusOne xSqPlusOne_monic

example : DegreeLT F (2 - xSqPlusOne.natDegree) = DegreeLT F 0 := by rw [natDegree_xSqPlusOne]
#guard quotEq.1 == 0

-- Divisor degree above the cutoff: `X³ + 1` has degree `3`, and `2 - 3 = 0` in `ℕ`.
private def xCubePlusOne : CPolynomial F := ofArray #[1, 0, 0, 1]

private theorem xCubePlusOne_monic : xCubePlusOne.monic := by decide +kernel
private theorem natDegree_xCubePlusOne : xCubePlusOne.natDegree = 3 := by decide +kernel

private def quotAbove : DegreeLT F (2 - xCubePlusOne.natDegree) :=
  linear.divByMonic xCubePlusOne xCubePlusOne_monic

example : DegreeLT F (2 - xCubePlusOne.natDegree) = DegreeLT F 0 := by
  rw [natDegree_xCubePlusOne]
#guard quotAbove.1 == 0

-- Cutoff zero: the only dividend is zero, and its quotient is zero.
private def quotZero : DegreeLT F (0 - xMinusOne.natDegree) :=
  (0 : DegreeLT F 0).divByMonic xMinusOne xMinusOne_monic

example : DegreeLT F (0 - xMinusOne.natDegree) = DegreeLT F 0 := by rw [natDegree_xMinusOne]
#guard quotZero.1 == 0

-- Division by `1` returns the dividend, at the same cutoff.
private theorem one_monic : (1 : CPolynomial F).monic := by decide +kernel
private theorem natDegree_one : (1 : CPolynomial F).natDegree = 0 := by decide +kernel

private def quotOne : DegreeLT F (4 - (1 : CPolynomial F).natDegree) :=
  xCubePlus.divByMonic 1 one_monic

example : DegreeLT F (4 - (1 : CPolynomial F).natDegree) = DegreeLT F 4 := by rw [natDegree_one]
#guard quotOne.1 == ofArray #[5, 2, 0, 1]

/-! ### Closure lemmas at small cutoffs

These examples are API smoke tests: they apply the closure lemmas at concrete cutoffs. The two
`#guard` lines at the end check the values of the subtraction and the negation by hand. -/

private theorem xMinusOne_mem : xMinusOne ∈ degreeLT (R := F) 2 :=
  mem_degreeLT_iff_size_le.mpr (by decide +kernel)

-- `(X + 1)(X - 1) = X² - 1` has degree less than `2 + 2 - 1`.
example : (ofFnEquiv 2 ![1, 1] : DegreeLT F 2).1 * xMinusOne ∈ degreeLT (R := F) 3 :=
  mul_mem_degreeLT (m := 2) (n := 2) (ofFnEquiv 2 ![1, 1]).2 xMinusOne_mem

-- A factor of cutoff zero is zero, and the product lies in `degreeLT (0 + 2 - 1)`.
example : (0 : CPolynomial F) * xMinusOne ∈ degreeLT (R := F) 1 :=
  mul_mem_degreeLT (m := 0) (n := 2) (zero_mem_degreeLT 0) xMinusOne_mem

example : xMinusOne - (ofFnEquiv 2 ![1, 1] : DegreeLT F 2).1 ∈ degreeLT (R := F) 2 :=
  sub_mem_degreeLT xMinusOne_mem (ofFnEquiv 2 ![1, 1]).2

example : -xMinusOne ∈ degreeLT (R := F) 2 := neg_mem_degreeLT xMinusOne_mem

-- `(X - 1) - (X + 1) = -2 = 5` and `-(X - 1) = 1 - X`.
#guard xMinusOne - ofArray #[1, 1] == ofArray #[5]
#guard -xMinusOne == ofArray #[1, 6]

end DegreeLTTest
end CompPolyTests
