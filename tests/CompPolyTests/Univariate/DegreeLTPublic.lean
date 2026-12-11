/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Univariate.DegreeLT
public meta import Mathlib.Algebra.Field.ZMod
public import CompPoly.Univariate.DegreeLT
public import Mathlib.Algebra.Field.ZMod

/-!
# Tests: the bounded-degree API through the public interface

These checks import `CompPoly.Univariate.DegreeLT` without `import all`, as a downstream library
does. Lean cannot reduce the cutoffs `n - q.natDegree` and `s.card` here, so each check moves a
value to a named cutoff with `DegreeLT.castLE` and proves the inequality from a lemma. No check
uses `▸` or `cast`.
-/

public meta section

namespace CompPolyTests
namespace DegreeLTPublicTest

open CompPoly CompPoly.CPolynomial

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev F : Type := ZMod 7

/-! ### A quotient at a named cutoff -/

/-- `X - 1` over `ZMod 7`, built from `X` and `C` so that its lemmas apply. -/
private def xMinusOne : CPolynomial F := X - C 1

private theorem xMinusOne_monic : xMinusOne.monic :=
  (monic_toPoly_iff _).mpr (by
    rw [xMinusOne, toPoly_sub, X_toPoly, C_toPoly]
    exact Polynomial.monic_X_sub_C 1)

private theorem natDegree_xMinusOne : xMinusOne.natDegree = 1 :=
  natDegree_X_sub_C 1

-- `X³ - 1`, with `-1 = 6` in `ZMod 7`.
private def cubeMinusOne : DegreeLT F 4 := ofFnEquiv 4 ![6, 0, 0, 1]

-- `X³ - 1 = (X - 1)(X² + X + 1)`. The quotient has cutoff `4 - 1 = 3`.
private def quot : DegreeLT F 3 :=
  (cubeMinusOne.divByMonic xMinusOne xMinusOne_monic).castLE
    (by have := natDegree_xMinusOne; omega)

#guard quot.1 == ofArray #[1, 1, 1]

example : quot.1 = cubeMinusOne.1.divByMonic xMinusOne := by
  rw [quot, DegreeLT.val_castLE, DegreeLT.val_divByMonic]

/-! ### An interpolant at an abstract cutoff -/

-- On `Finset.univ : Finset (Fin N)` the interpolant has cutoff `(Finset.univ).card`, which `simp`
-- rewrites to `N`.
private def interpAt (N : ℕ) (x : Fin N → ℚ) (hx : Set.InjOn x (Finset.univ : Finset (Fin N)))
    (y : Fin N → ℚ) : DegreeLT ℚ N :=
  (DegreeLT.interpolate Finset.univ x hx y).castLE (by simp)

-- The projection lemmas carry the node values through `castLE`.
example (N : ℕ) (x : Fin N → ℚ) (hx : Set.InjOn x (Finset.univ : Finset (Fin N)))
    (y : Fin N → ℚ) (i : Fin N) : (interpAt N x hx y).1.eval (x i) = y i := by
  rw [interpAt, DegreeLT.val_castLE, DegreeLT.val_interpolate]
  exact CLagrange.eval_interpolate_at_node y hx (Finset.mem_univ i)

-- `X² - 1` takes the values `0, 0, 3` at `1, -1, 2`.
#guard (interpAt 3 ![1, -1, 2] (show Function.Injective (![1, -1, 2] : Fin 3 → ℚ) by decide).injOn
  ![0, 0, 3]).1 == ofArray #[-1, 0, 1]

end DegreeLTPublicTest
end CompPolyTests
