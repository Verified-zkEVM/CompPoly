/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Piotr Paradzinski
-/
module

import CompPoly.Multilinear.Basic

/-!
# Multilinear polynomial tests

Regression tests for rewriting with additive laws.
-/

open CompPoly

example {R : Type} [CommRing R] {n : ℕ}
    (p : CMlPolynomial R n) :
    0 + p = p := by
  rw [zero_add]

example {R : Type} [CommRing R] {n : ℕ}
    (p : CMlPolynomialEval R n) :
    0 + p = p := by
  rw [zero_add]
