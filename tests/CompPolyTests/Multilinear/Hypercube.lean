/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca, Aristotle (Harmonic), scaraven, Tom Wambsgans

Derived-source notice:
Copyright 2026 Succinct Labs, Benedikt Bunz, and William Wang
Licensed under the Apache License, Version 2.0.
Copyright (c) 2026 leanEthereum
Copyright (c) 2026 leanerVM Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Modified for CompPoly: the hypercube-table part only, over `ℤ` instead of leanVM's field;
`boolVec` replaced by CompPoly's `vertex`, with the lemmas renamed to match.
Source:
https://github.com/leanEthereum/leanVM/blob/7ae421fbc928e4e561daef4afee31d809a3e180d/formal/lean_vm/tests/LeanVMTests/Protocol/Multilinear.lean
-/
module

public import CompPoly.Multilinear.Hypercube
meta import CompPoly.Multilinear.Hypercube

/-!
# Hypercube table tests

Compiled checks (`#guard`) over `ℤ` of the generic identities on a two-variable table: cube
points read entries, the Lagrange basis sums to one, evaluation is the weighted sum, a Boolean
high coordinate selects a slice, and a placed table keeps its cube sum and picks up the
Lagrange weight of its slot. The last section derives two special cases a consumer may want
from the generic lemmas, to show they need no lemma of their own.
-/

namespace CompPolyTests.Hypercube

open CompPoly CMlPolynomialEval

@[expose] public section

/-- The table `[1, 2, 3, 4]` on two variables. -/
def tbl : CMlPolynomialEval ℤ 2 := #v[1, 2, 3, 4]

/-- An off-cube point. -/
def pt : Vector ℤ 2 := #v[5, 9]

-- A cube point reads the entry (`evalMle_vertex`): index 2 is `(0, 1)`, the third entry.
#guard evalMle tbl (vertex (⟨2, by decide⟩ : Fin (2 ^ 2))) = 3
-- The Lagrange basis sums to one off the cube (`sumCube_lagrangeBasis`).
#guard sumCube (lagrangeBasis pt) = 1
-- Evaluation is the weighted sum (`evalMle_eq_sum`).
#guard evalMle tbl pt = sumCube (hadamard (lagrangeBasis pt) tbl)
-- A constant table extends to the constant (`evalMle_replicate`).
#guard evalMle (Vector.replicate (2 ^ 2) (7 : ℤ)) pt = 7
-- Selection (`evalMle_append_vertex`): high coordinate `1` selects the slice `[3, 4]`.
#guard evalMle tbl (#v[(7 : ℤ)] ++ (vertex (⟨1, by decide⟩ : Fin (2 ^ 1)) : Vector ℤ 1)) =
  evalMle (#v[3, 4] : CMlPolynomialEval ℤ 1) #v[7]
-- Mutation: high coordinate `0` selects the other slice, which answers differently.
#guard evalMle tbl (#v[(7 : ℤ)] ++ (vertex (⟨0, by decide⟩ : Fin (2 ^ 1)) : Vector ℤ 1)) ≠
  evalMle (#v[3, 4] : CMlPolynomialEval ℤ 1) #v[7]

/-! ### Placing a table on a slice -/

-- The table at slot 2 of four: entries 4 and 5 of eight, zero elsewhere.
#guard (placeSlice (R := ℤ) (k := 1) (m := 2) #v[3, 4] ⟨2, by decide⟩).toList =
  [0, 0, 0, 0, 3, 4, 0, 0]
-- Reading the slot back returns the table; another slot is empty (`slice_placeSlice`).
#guard slice (k := 1) (m := 2)
    (placeSlice (#v[3, 4] : CMlPolynomialEval ℤ 1) (⟨2, by decide⟩ : Fin (2 ^ 2)))
    (⟨2, by decide⟩ : Fin (2 ^ 2)) = #v[3, 4]
#guard slice (k := 1) (m := 2)
    (placeSlice (#v[3, 4] : CMlPolynomialEval ℤ 1) (⟨2, by decide⟩ : Fin (2 ^ 2)))
    (⟨1, by decide⟩ : Fin (2 ^ 2)) = #v[0, 0]
-- Placing keeps the cube sum, whatever the slot.
#guard sumCube (placeSlice tbl (⟨1, by decide⟩ : Fin (2 ^ 1))) = sumCube tbl
#guard sumCube (placeSlice tbl (⟨0, by decide⟩ : Fin (2 ^ 1))) = sumCube tbl
-- Its extension is the table's, times the Lagrange weight of the slot (`evalMle_placeSlice`).
#guard evalMle (placeSlice tbl (⟨1, by decide⟩ : Fin (2 ^ 1))) (pt ++ #v[(11 : ℤ)]) =
  (lagrangeBasis (#v[(11 : ℤ)]))[1] * evalMle tbl pt
-- Mutation: the other slot carries the other weight.
#guard evalMle (placeSlice tbl (⟨0, by decide⟩ : Fin (2 ^ 1))) (pt ++ #v[(11 : ℤ)]) ≠
  evalMle (placeSlice tbl (⟨1, by decide⟩ : Fin (2 ^ 1))) (pt ++ #v[(11 : ℤ)])

/-! ### The two corners -/

#guard (vertex (⟨0, by decide⟩ : Fin (2 ^ 3)) : Vector ℤ 3) = #v[0, 0, 0]
#guard (vertex (onesIndex 3) : Vector ℤ 3) = #v[1, 1, 1]
-- The Lagrange basis at the corners: the product of the coordinates, and of their complements.
#guard (lagrangeBasis (#v[5, 9, 11] : Vector ℤ 3))[(onesIndex 3).val] = 5 * 9 * 11
#guard (lagrangeBasis (#v[5, 9, 11] : Vector ℤ 3))[0] = (1 - 5) * (1 - 9) * (1 - 11)

/-! ### Special cases are corollaries

Evaluating at a point whose coordinates past the first `k` are all zero reads the first slice:
no lemma about such points is needed, the selection identity at index zero is that statement. -/

example {R : Type} [CommRing R] {k m : ℕ} (t : CMlPolynomialEval R (k + m)) (z : Vector R k) :
    evalMle t (z ++ Vector.replicate m (0 : R)) =
      evalMle (slice t (⟨0, Nat.two_pow_pos m⟩ : Fin (2 ^ m))) z := by
  rw [← vertex_zero, evalMle_append_vertex]

-- On a table of two variables, at `(r, 0)`: the line through the first two entries.
#guard evalMle tbl ((#v[(7 : ℤ)] : Vector ℤ 1) ++ Vector.replicate 1 (0 : ℤ)) = (1 - 7) * 1 + 7 * 2
-- Mutation: at `(r, 1)` it is the line through the last two.
#guard evalMle tbl ((#v[(7 : ℤ)] : Vector ℤ 1) ++ Vector.replicate 1 (1 : ℤ)) = (1 - 7) * 3 + 7 * 4

end

end CompPolyTests.Hypercube
