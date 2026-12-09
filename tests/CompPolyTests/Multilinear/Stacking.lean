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
Modified for CompPoly: tables over `ℤ` and points over `ℚ` instead of leanVM's two fields.
Source:
https://github.com/leanEthereum/leanVM/blob/7ae421fbc928e4e561daef4afee31d809a3e180d/formal/lean_vm/tests/LeanVMTests/Protocol/Stacking.lean
-/
module

public import CompPoly.Multilinear.Stacking
public import Mathlib.Data.ZMod.Defs
meta import CompPoly.Multilinear.Stacking

/-!
# Aligned stacking tests

Three blocks on 2, 1 and 0 variables (heights 4, 2, 1), largest first, stacked on three
variables: the offsets and selectors decided in the kernel, the stack's entries, the selection
identity evaluated for every block and with both pads for the first, the same layout read at
points of `ℚ` while the tables stay over `ℤ`, the empty layout, a stack too small for its
tables, and a map of the entries that is not injective.
-/

namespace CompPolyTests.Stacking

open CompPoly CMlPolynomialEval

@[expose] public section

/-- Blocks on 2, 1 and 0 variables: heights 4, 2, 1. -/
def blocks : Blocks where
  n := 3
  size := ![2, 1, 0]
  descending := by
    show ∀ a b : Fin 3, a ≤ b → ![2, 1, 0] b ≤ ![2, 1, 0] a
    decide

/-- The tables `[1, 2, 3, 4]`, `[5, 6]`, `[7]` over `ℤ`. -/
def tables : blocks.Tables ℤ :=
  show (b : Fin 3) → CMlPolynomialEval ℤ (![2, 1, 0] b) from fun b ↦ match b with
    | 0 => (#v[1, 2, 3, 4] : CMlPolynomialEval ℤ 2)
    | 1 => (#v[5, 6] : CMlPolynomialEval ℤ 1)
    | 2 => (#v[7] : CMlPolynomialEval ℤ 0)

/-- The blocks fit on three variables. -/
theorem blocks_total_le : blocks.total ≤ 2 ^ 3 := by decide

-- Offsets are prefix sums of the heights; selectors are the offsets shifted by the sizes.
example : blocks.total = 7 := by decide
example : blocks.offset (1 : Fin 3) = 4 := by decide
example : blocks.offset (2 : Fin 3) = 6 := by decide
example : (blocks.selector blocks_total_le (0 : Fin 3)).val = 0 := by decide
example : (blocks.selector blocks_total_le (1 : Fin 3)).val = 2 := by decide
example : (blocks.selector blocks_total_le (2 : Fin 3)).val = 6 := by decide

/-- The stack with pad `0`. -/
def stack0 : CMlPolynomialEval ℤ 3 := blocks.stackAt tables 3 0

-- The stack lays the blocks out in order and pads the last entry.
#guard stack0 = #v[1, 2, 3, 4, 5, 6, 7, 0]
#guard blocks.stackAt tables 3 1 = #v[1, 2, 3, 4, 5, 6, 7, 1]

-- A lifted point is the point followed by the selector bits, low bit first.
#guard blocks.extendPoint blocks_total_le (0 : Fin 3) (#v[9, 11] : Vector ℤ 2) = #v[9, 11, 0]
#guard blocks.extendPoint blocks_total_le (1 : Fin 3) (#v[13] : Vector ℤ 1) = #v[13, 0, 1]
#guard blocks.extendPoint blocks_total_le (2 : Fin 3) (#v[] : Vector ℤ 0) = #v[0, 1, 1]

-- The selection identity: block 0 at `(9, 11)`, with either pad.
#guard evalMle stack0 (blocks.extendPoint blocks_total_le (0 : Fin 3) (#v[9, 11] : Vector ℤ 2)) =
  evalMle (#v[1, 2, 3, 4] : CMlPolynomialEval ℤ 2) #v[9, 11]
#guard evalMle (blocks.stackAt tables 3 1)
    (blocks.extendPoint blocks_total_le (0 : Fin 3) (#v[9, 11] : Vector ℤ 2)) =
  evalMle (#v[1, 2, 3, 4] : CMlPolynomialEval ℤ 2) #v[9, 11]
-- Block 1 at `13`, block 2 at the empty point.
#guard evalMle stack0 (blocks.extendPoint blocks_total_le (1 : Fin 3) (#v[13] : Vector ℤ 1)) =
  evalMle (#v[5, 6] : CMlPolynomialEval ℤ 1) #v[13]
#guard evalMle stack0 (blocks.extendPoint blocks_total_le (2 : Fin 3) (#v[] : Vector ℤ 0)) = 7
-- Mutation: with block 1's selector bits reversed, `(1, 0)`, the stack does not answer block 1.
#guard evalMle stack0 (#v[13, 1, 0] : Vector ℤ 3) ≠
  evalMle (#v[5, 6] : CMlPolynomialEval ℤ 1) #v[13]

/-! ## One layout, points in another ring -/

-- Mapping the stack maps the tables and the pad.
example : CMlPolynomialEval.map (Int.castRingHom ℚ) stack0 =
    blocks.stackAt (fun b ↦ CMlPolynomialEval.map (Int.castRingHom ℚ) (tables b)) 3 0 := by
  simpa only [stack0, map_zero] using blocks.map_stackAt (Int.castRingHom ℚ) tables 3 0

example : CMlPolynomialEval.map (Int.castRingHom ℚ) (blocks.stackAt tables 3 1) =
    blocks.stackAt (fun b ↦ CMlPolynomialEval.map (Int.castRingHom ℚ) (tables b)) 3 1 := by
  simpa only [map_one] using blocks.map_stackAt (Int.castRingHom ℚ) tables 3 1

-- The identity at every point of `ℚ`, not only at integer points.
example (z : Vector ℚ 2) :
    eval₂Mle stack0 (Int.castRingHom ℚ) (blocks.extendPoint blocks_total_le (0 : Fin 3) z) =
      eval₂Mle (tables (0 : Fin 3)) (Int.castRingHom ℚ) z :=
  blocks.stack_eval₂ (Int.castRingHom ℚ) tables blocks_total_le 0 (0 : Fin 3) z

-- At a point whose coordinates are not integers.
#guard eval₂Mle stack0 (Int.castRingHom ℚ) (#v[1 / 2, 1 / 3, 0] : Vector ℚ 3) =
  eval₂Mle (tables (0 : Fin 3)) (Int.castRingHom ℚ) #v[1 / 2, 1 / 3]

/-! ## Boundary layouts -/

/-- The layout with no block. -/
def emptyBlocks : Blocks where
  n := 0
  size := Fin.elim0
  descending := fun i ↦ Fin.elim0 i

/-- The one family of tables on the empty layout. -/
def emptyTables : emptyBlocks.Tables ℤ := fun b ↦ Fin.elim0 b

-- With no block the stack is the pad, on zero variables too.
#guard emptyBlocks.stackAt emptyTables 0 1 = (#v[1] : CMlPolynomialEval ℤ 0)
#guard emptyBlocks.stackAt emptyTables 2 1 = (#v[1, 1, 1, 1] : CMlPolynomialEval ℤ 2)

-- A stack too small for its tables truncates, and mapping still commutes with it.
example : ¬ blocks.total ≤ 2 ^ 0 := by decide
#guard blocks.stackAt tables 0 1 = (#v[1] : CMlPolynomialEval ℤ 0)
example : CMlPolynomialEval.map (Int.castRingHom ℚ) (blocks.stackAt tables 0 1) =
    blocks.stackAt (fun b ↦ CMlPolynomialEval.map (Int.castRingHom ℚ) (tables b)) 0 1 := by
  simpa only [map_one] using blocks.map_stackAt (Int.castRingHom ℚ) tables 0 1

-- The map need not be injective: this one identifies 0 and 5, and sends the pad 7 to 2.
example : ¬ Function.Injective (Int.castRingHom (ZMod 5)) := by
  intro h
  have h05 : (0 : ℤ) = 5 := h (by decide)
  omega

example (B : Blocks) (t : B.Tables ℤ) (μ : ℕ) :
    CMlPolynomialEval.map (Int.castRingHom (ZMod 5)) (B.stackAt t μ 7) =
      B.stackAt (fun b ↦ CMlPolynomialEval.map (Int.castRingHom (ZMod 5)) (t b)) μ 2 := by
  have hpad : (Int.castRingHom (ZMod 5)) 7 = 2 := by decide
  simpa only [hpad] using B.map_stackAt (Int.castRingHom (ZMod 5)) t μ 7

end

end CompPolyTests.Stacking
