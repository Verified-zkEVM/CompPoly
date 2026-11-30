/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Multilinear.ArrayKernels
public import CompPoly.Multilinear.ArrayKernels

/-!
# Array-kernel regressions

Executable checks that the in-place fold and the doubling table agree with `evalMle` and
`lagrangeBasis` on small integer inputs. They cover zero variables and a table that the caller
still holds after the fold.
-/

public meta section

namespace CompPolyTests.ArrayKernels

open CompPoly CMlPolynomialEval

private def table3 : CMlPolynomialEval ℤ 3 := #v[5, -2, 7, 0, 3, 11, -4, 9]

private def point3 : Vector ℤ 3 := #v[2, -3, 4]

-- The fold agrees with `evalMle` and with the dot product against the Lagrange basis.
#guard evalMleFold table3 point3 == evalMle table3 point3
#guard evalMleFold table3 point3 == eval table3 point3

-- On a corner `x` of the hypercube the fold reads entry `x₀ + 2 x₁ + 4 x₂` of the table.
#guard evalMleFold table3 #v[1, 0, 1] == 11
#guard evalMleFold table3 #v[0, 1, 1] == -4

-- Zero variables: the table's only entry.
#guard evalMleFold (#v[42] : CMlPolynomialEval ℤ 0) #v[] == 42

-- The fold works on a copy when the caller still holds the table: the result is right and the
-- held table still has its original entries.
#guard
  let p := table3
  let v := evalMleFold p point3
  v == 85 && p.toArray.toList == [5, -2, 7, 0, 3, 11, -4, 9]

-- Entry `k` of the doubling table is the product over the bits of `k`, low bit first.
#guard (lagrangeBasisFast (#v[2, 3] : Vector ℤ 2)).toArray == #[2, -4, -3, 6]
#guard (lagrangeBasisFast point3).toArray == (lagrangeBasis point3).toArray
#guard (lagrangeBasisFast (#v[] : Vector ℤ 0)).toArray == #[1]

example (p : CMlPolynomialEval ℤ 3) (x : Vector ℤ 3) : evalMleFold p x = evalMle p x :=
  evalMleFold_eq_evalMle p x

example (w : Vector ℤ 3) : lagrangeBasisFast w = lagrangeBasis w :=
  lagrangeBasisFast_eq_lagrangeBasis w

end CompPolyTests.ArrayKernels
