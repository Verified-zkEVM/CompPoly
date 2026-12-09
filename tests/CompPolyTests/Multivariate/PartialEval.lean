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

-- The named generator lemmas give the same results.
example (a c : ℚ) :
    partialEvalFirst (n := 1) a (CMvPolynomial.C c) = CMvPolynomial.C c :=
  partialEvalFirst_C a c

example (a : ℚ) :
    partialEvalFirst (n := 1) a (CMvPolynomial.X 0) = CMvPolynomial.C a :=
  partialEvalFirst_X_zero a

example (a : ℚ) (i : Fin 1) :
    partialEvalFirst a (CMvPolynomial.X i.succ) = CMvPolynomial.X i :=
  partialEvalFirst_X_succ a i

/-! ## Action on ring operations -/

-- `simp` pushes `partialEvalFirst` through a product, a sum, and a constant. This is
-- the shape of a Sum-check summand `eq(τ, ·) * G`.
example (a : ℚ) (p q : CMvPolynomial 3 ℚ) :
    partialEvalFirst a (p * q + CMvPolynomial.C 2)
      = partialEvalFirst a p * partialEvalFirst a q + CMvPolynomial.C 2 := by
  simp only [partialEvalFirst_add, partialEvalFirst_mul, partialEvalFirst_C]

-- On the concrete polynomial `(X 0 - X 1) * X 1`, fixing variable `0` to `2`
-- gives `(C 2 - X 0) * X 0`.
example :
    partialEvalFirst (2 : ℚ)
        ((CMvPolynomial.X 0 - CMvPolynomial.X 1) * CMvPolynomial.X 1 : CMvPolynomial 2 ℚ)
      = (CMvPolynomial.C 2 - CMvPolynomial.X 0) * CMvPolynomial.X 0 := by
  simp only [partialEvalFirst_mul, partialEvalFirst_sub, partialEvalFirst_X_zero,
    show (1 : Fin 2) = Fin.succ 0 from rfl, partialEvalFirst_X_succ]

-- `partialEvalFirst_one` and `partialEvalFirst_neg`.
example (a : ℚ) (p : CMvPolynomial 2 ℚ) :
    partialEvalFirst a (-p + 1) = -partialEvalFirst a p + 1 := by
  simp only [partialEvalFirst_add, partialEvalFirst_neg, partialEvalFirst_one]

example (a : ℚ) : partialEvalFirst a (0 : CMvPolynomial 2 ℚ) = 0 :=
  partialEvalFirst_zero a

-- The bundled homomorphism gives the rest of the `map_*` API, such as `map_pow`.
example (a : ℚ) (p : CMvPolynomial 2 ℚ) :
    partialEvalFirst a (p ^ 3) = partialEvalFirst a p ^ 3 := by
  simp only [← partialEvalFirstHom_apply, _root_.map_pow]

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
