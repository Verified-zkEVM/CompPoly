module

import CompPoly.Multilinear.Basic

open CompPoly

example {R : Type} [CommRing R] {n : ℕ}
    (p : CMlPolynomial R n) :
    0 + p = p := by
  rw [zero_add]

example {R : Type} [CommRing R] {n : ℕ}
    (p : CMlPolynomialEval R n) :
    0 + p = p := by
  rw [zero_add]
