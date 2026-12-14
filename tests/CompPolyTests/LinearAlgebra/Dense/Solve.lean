/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.LinearAlgebra.Dense.Solve
public meta import Mathlib.Algebra.Field.ZMod
public meta import Mathlib.Data.Fin.VecNotation

/-!
# Dense linear solver tests

Check simultaneous recovery, row swaps, singular systems and empty dimensions.
-/

public meta section

namespace CompPolyTests

open CompPoly

namespace LinearAlgebra.Dense.Solve

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Evaluate cubics at 1, 2, 3 and 4. -/
private def vandermonde (i w : Fin 4) : ZMod 17 := (i.val + 1 : ZMod 17) ^ w.val

/-- Each right-hand side lists the four values of one polynomial. -/
private def values : Fin 3 → Fin 4 → ZMod 17 :=
  ![![10, 15, 6, 7], ![13, 4, 8, 5], ![1, 2, 3, 4]]

/-- info: true -/
#guard_msgs in
#eval ((DenseMatrix.solveLinearMulti vandermonde values).map fun x ↦
  List.ofFn fun j ↦ List.ofFn (x j)) == some [[1, 2, 3, 4], [4, 0, 1, 8], [0, 1, 0, 0]]

/-- The first pivot requires a row swap. -/
private def needsSwap : Fin 2 → Fin 2 → ZMod 3 := ![![0, 2], ![1, 2]]

#guard (DenseMatrix.solveLinear needsSwap ![2, 0]).map List.ofFn == some [1, 1]

/-- The second row is twice the first. The second pivot fails even for consistent data. -/
private def singular : Fin 2 → Fin 2 → ZMod 3 := ![![1, 2], ![2, 1]]

#guard (DenseMatrix.solveLinearMulti singular ![![1, 2], ![2, 1]]).isNone
#guard (DenseMatrix.solveLinear singular ![1, 2]).isNone

example (B : Fin 2 → Fin 2 → ZMod 3) :
    DenseMatrix.solveLinearMulti (fun _ _ ↦ 0) B = none := by
  apply DenseMatrix.solveLinearMulti_of_singular
  intro hinj
  have h : (fun _ : Fin 2 ↦ (0 : ZMod 3)) = (fun _ ↦ 1) := hinj (by simp)
  exact zero_ne_one (congrFun h 0)

-- With no rows every right-hand side has the unique empty solution.
#guard (DenseMatrix.solveLinearMulti (N := 0) (M := 2) (F := ZMod 3)
  Fin.elim0 (fun _ ↦ Fin.elim0)).isSome

-- With no right-hand sides the solver still checks every pivot.
#guard (DenseMatrix.solveLinearMulti (M := 0) needsSwap Fin.elim0).isSome
#guard (DenseMatrix.solveLinearMulti (M := 0) singular Fin.elim0).isNone

/--
info: 'CompPoly.DenseMatrix.solveLinearMulti_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DenseMatrix.solveLinearMulti_spec

/--
info: 'CompPoly.DenseMatrix.solveLinearMulti_of_singular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DenseMatrix.solveLinearMulti_of_singular

/--
info: 'CompPoly.DenseMatrix.solveLinear_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DenseMatrix.solveLinear_spec

/--
info: 'CompPoly.DenseMatrix.solveLinear_of_singular' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DenseMatrix.solveLinear_of_singular

end LinearAlgebra.Dense.Solve

end CompPolyTests
