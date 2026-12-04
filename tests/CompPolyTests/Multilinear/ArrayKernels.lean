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

Executable checks that the in-place fold and the doubling table agree with `evalMle`, `eval`
and `lagrangeBasis` on small integer inputs, including zero and one variable.
-/

public meta section

namespace CompPolyTests.ArrayKernels

open CompPoly CMlPolynomialEval

private def table3 : CMlPolynomialEval ℤ 3 := #v[5, -2, 7, 0, 3, 11, -4, 9]

private def point3 : Vector ℤ 3 := #v[2, -3, 4]

private def table1 : CMlPolynomialEval ℤ 1 := #v[3, 10]

private def point1 : Vector ℤ 1 := #v[5]

-- The fold agrees with `evalMle` and with the dot product against the Lagrange basis. The value
-- 85 is `∑ k, table3[k] * ∏ j, (if bit j of k is set then x[j] else 1 - x[j])`, computed by hand.
#guard evalMleFold table3 point3 == evalMle table3 point3
#guard evalMleFold table3 point3 == eval table3 point3
#guard evalMleFold table3 point3 == 85

-- On a corner `x` of the hypercube the fold reads entry `x₀ + 2 x₁ + 4 x₂` of the table.
#guard evalMleFold table3 #v[1, 0, 1] == 11
#guard evalMleFold table3 #v[0, 1, 1] == -4

-- Zero variables: the table's only entry.
#guard evalMleFold (#v[42] : CMlPolynomialEval ℤ 0) #v[] == 42

-- One variable: the line through the two entries, `3 + 5 * (10 - 3) = 38`.
#guard evalMleFold table1 point1 == evalMle table1 point1
#guard evalMleFold table1 point1 == eval table1 point1
#guard evalMleFold table1 point1 == 38

-- Entry `k` of the doubling table is the product over the bits of `k`, low bit first.
#guard (lagrangeBasisFast (#v[2, 3] : Vector ℤ 2)).toArray == #[2, -4, -3, 6]
#guard (lagrangeBasisFast point3).toArray == (lagrangeBasis point3).toArray
#guard (lagrangeBasisFast (#v[] : Vector ℤ 0)).toArray == #[1]
#guard (lagrangeBasisFast point1).toArray == (lagrangeBasis point1).toArray
#guard (lagrangeBasisFast point1).toArray == #[-4, 5]

end CompPolyTests.ArrayKernels
