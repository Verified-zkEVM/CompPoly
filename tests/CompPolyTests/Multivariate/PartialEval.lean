/-
Copyright (c) 2026 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Derek Sorensen
-/
module

public import CompPoly.Multivariate.Eval
public import CompPoly.Multivariate.PartialEval

/-!
  # Multivariate Partial Evaluation Tests

  Checks what `partialEvalFirst` does on generators and ring operations, that it
  agrees with direct evaluation on a concrete polynomial, and that it does not
  raise the degree of the remaining variables.

  The checks are symbolic rather than `decide`-based: `CMvPolynomial` is carried
  by a quotient of `Std.ExtTreeMap`, so kernel reduction gets stuck on
  `Quot.lift` (the same reason `Multivariate/Restrict.lean`'s tests are
  symbolic).
-/

@[expose] public section

namespace CPoly

open _root_.CPoly.CMvPolynomial

/-- `eval` on a variable. The library has `eval_C`/`eval_add`/`eval_mul` as
`simp` lemmas but no `eval_X`, so the concrete check below supplies it. -/
private lemma eval_X_apply {n : ℕ} {R : Type*} [CommSemiring R] [BEq R] [LawfulBEq R]
    (i : Fin n) (v : Fin n → R) :
    (CMvPolynomial.X i : CMvPolynomial n R).eval v = v i := by
  simp [eval_equiv, fromCMvPolynomial_X]

/-! ## Action on generators -/

-- Fixing variable `0` leaves constants alone.
example (a c : ℚ) :
    partialEvalFirst (n := 1) a (CMvPolynomial.C c) = CMvPolynomial.C c := by
  simp only [partialEvalFirst, Nat.reduceAdd, bind₁_C]

-- Variable `0` becomes the scalar it was fixed to.
example (a : ℚ) :
    partialEvalFirst (n := 1) a (CMvPolynomial.X 0) = CMvPolynomial.C a := by
  simp only [partialEvalFirst, Nat.reduceAdd, Fin.isValue, bind₁_X, Fin.cons_zero]

-- Every other variable is shifted down by one.
example (a : ℚ) (i : Fin 1) :
    partialEvalFirst a (CMvPolynomial.X i.succ) = CMvPolynomial.X i := by
  simp only [partialEvalFirst, Nat.reduceAdd, bind₁_X, Fin.cons_succ]

/-! ## Action on ring operations -/

-- Bare `simp` uses the generator and ring-operation lemmas: a constant, `X 0`, and
-- `X j.succ` for a symbolic `j`, combined by a product and a sum. This is the shape
-- of a Sum-check summand `eq(τ, ·) * G`.
example (a c : ℚ) (j : Fin 2) (p : CMvPolynomial 3 ℚ) :
    partialEvalFirst a (CMvPolynomial.C c * CMvPolynomial.X 0 * p + CMvPolynomial.X j.succ)
      = CMvPolynomial.C c * CMvPolynomial.C a * partialEvalFirst a p + CMvPolynomial.X j := by
  simp

-- Bare `simp` also handles one, negation and subtraction.
example (a : ℚ) (p q : CMvPolynomial 2 ℚ) :
    partialEvalFirst a (-p + 1 - q) = -partialEvalFirst a p + 1 - partialEvalFirst a q := by
  simp

-- Bare `simp` sends the zero polynomial to zero. Inside a sum, `add_zero` would remove
-- the zero first, so this goal is standalone.
example (a : ℚ) : partialEvalFirst a (0 : CMvPolynomial 2 ℚ) = 0 := by
  simp

-- A literal index such as `1 : Fin 2` is not syntactically a successor, so
-- `partialEvalFirst_X_succ` needs the rewrite `1 = Fin.succ 0` first. That rewrite
-- is not a `simp` lemma because it loops against `Fin.succ_zero_eq_one`. On
-- `(X 0 - X 1) * X 1`, fixing variable `0` to `2` gives `(C 2 - X 0) * X 0`.
example :
    partialEvalFirst (2 : ℚ)
        ((CMvPolynomial.X 0 - CMvPolynomial.X 1) * CMvPolynomial.X 1 : CMvPolynomial 2 ℚ)
      = (CMvPolynomial.C 2 - CMvPolynomial.X 0) * CMvPolynomial.X 0 := by
  simp only [partialEvalFirst_mul, partialEvalFirst_sub, partialEvalFirst_X_zero,
    show (1 : Fin 2) = Fin.succ 0 from rfl, partialEvalFirst_X_succ]

/-! ## The bundled homomorphism -/

-- `partialEvalFirstHom_apply` has low `simp` priority, so bare `simp` applies `map_pow`
-- to the homomorphism before it unfolds the homomorphism.
example (a : ℚ) (p : CMvPolynomial 2 ℚ) (k : ℕ) :
    partialEvalFirstHom a (p ^ k) = partialEvalFirstHom a p ^ k := by
  simp

-- A mixed goal with a power, a product, a finite sum and a constant.
example (a : ℚ) (p q : CMvPolynomial 2 ℚ) (f : Fin 3 → CMvPolynomial 2 ℚ) (k : ℕ) :
    partialEvalFirstHom a (p ^ k * q + ∑ i, f i + CMvPolynomial.C 5)
      = partialEvalFirst a p ^ k * partialEvalFirst a q
        + ∑ i, partialEvalFirst a (f i) + CMvPolynomial.C 5 := by
  simp

/-! ## Agreement with direct evaluation -/

/-- `X 0 * X 1 + 3` over `Fin 2`. -/
private def testPoly : CMvPolynomial 2 ℚ :=
  CMvPolynomial.X 0 * CMvPolynomial.X 1 + CMvPolynomial.C 3

-- Fixing variable `0` to `2`, then evaluating the remaining variable at `5`,
-- gives `2 * 5 + 3 = 13`.
example : (partialEvalFirst (2 : ℚ) testPoly).eval (fun _ => 5) = 13 := by
  rw [partialEvalFirst_eval]
  simp only [testPoly, eval_add, eval_mul, eval_C, eval_X_apply, Fin.cons_zero]
  norm_num

-- The same value reached through the general theorem rather than by computing.
example :
    (partialEvalFirst (2 : ℚ) testPoly).eval (fun _ => 5)
      = testPoly.eval (Fin.cons 2 (fun _ => 5)) :=
  partialEvalFirst_eval _ _ _

/-! ## Degree preservation -/

-- Fixing a variable cannot raise the degree of any variable that remains: a
-- bound on variable `1` of `p` transfers to variable `0` of the restriction.
example (a : ℚ) (deg : ℕ) (p : CMvPolynomial 2 ℚ)
    (hp : ∀ mono ∈ Lawful.monomials p, mono.degreeOf (Fin.succ 0) ≤ deg) :
    ∀ mono ∈ Lawful.monomials (partialEvalFirst a p), mono.degreeOf 0 ≤ deg :=
  partialEvalFirst_degreeOf_le a 0 p hp

-- The same bound stated with `CMvPolynomial.degreeOf`.
example (a : ℚ) (p : CMvPolynomial 2 ℚ) :
    (partialEvalFirst a p).degreeOf 0 ≤ p.degreeOf 1 :=
  degreeOf_partialEvalFirst_le a 0 p

-- The bound needs no `Nontrivial` instance on the coefficients.
example {R : Type} [CommSemiring R] [BEq R] [LawfulBEq R] (a : R) (j : Fin 2)
    (p : CMvPolynomial 3 R) :
    (partialEvalFirst a p).degreeOf j ≤ p.degreeOf j.succ :=
  degreeOf_partialEvalFirst_le a j p

end CPoly
