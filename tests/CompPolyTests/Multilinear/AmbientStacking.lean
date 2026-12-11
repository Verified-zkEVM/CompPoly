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
https://github.com/leanEthereum/leanVM/blob/7ae421fbc928e4e561daef4afee31d809a3e180d/formal/lean_vm/tests/LeanVMTests/Protocol/AmbientStacking.lean
-/
module

public import CompPoly.Multilinear.AmbientStacking
public import CompPolyTests.Multilinear.Stacking
meta import CompPoly.Multilinear.AmbientStacking
meta import CompPolyTests.Multilinear.Stacking

/-!
# Ambient stacking tests

An empty layout evaluates to its pad, a full layout has weights summing to one and a layout
with a gap does not, and the decomposition is evaluated on both sides at a point of `ℚ` off the
cube, with the pad term dropped as the mutation.
-/

namespace CompPolyTests.Stacking

open CompPoly CMlPolynomialEval

@[expose] public section

/-! ## The empty layout -/

example (z : Vector ℤ 2) : evalMle (emptyBlocks.stackAt emptyTables 2 1) z = 1 := by
  have ht : emptyBlocks.stackAt emptyTables 2 1 = Vector.replicate (2 ^ 2) (1 : ℤ) := by
    apply Vector.ext
    intro i hi
    rw [emptyBlocks.stackAt_getElem_of_total_le emptyTables 1 hi (by
      have he : emptyBlocks.total = 0 := by decide
      rw [he]
      exact Nat.zero_le i)]
    simp only [Vector.getElem_replicate]
  rw [ht]
  exact evalMle_replicate 1 z

#guard evalMle (emptyBlocks.stackAt emptyTables 2 1) (#v[5, 9] : Vector ℤ 2) = 1

/-! ## Weights of a full layout and of a layout with a gap -/

/-- Blocks on 1, 0 and 0 variables: heights 2, 1, 1, which fill a stack of height 4. -/
def fullBlocks : Blocks where
  n := 3
  size := ![1, 0, 0]
  descending := by
    show ∀ a b : Fin 3, a ≤ b → ![1, 0, 0] b ≤ ![1, 0, 0] a
    decide

theorem fullBlocks_total : fullBlocks.total = 2 ^ 2 := by decide

example (z : Vector ℤ 2) :
    (∑ b : Fin fullBlocks.n, fullBlocks.selectorWeight fullBlocks_total.le b z) = 1 :=
  fullBlocks.sum_selectorWeight_of_total_eq fullBlocks_total z

-- The weights of the full layout sum to one off the cube.
#guard (∑ b : Fin fullBlocks.n,
  fullBlocks.selectorWeight fullBlocks_total.le b (#v[5, 9] : Vector ℤ 2)) = 1
-- Those of the fixture, which leaves one cell uncovered, do not.
#guard (∑ b : Fin blocks.n,
  blocks.selectorWeight blocks_total_le b (#v[5, 9, 11] : Vector ℤ 3)) ≠ 1
-- At a lifted point of a block, that block's weight is one.
#guard blocks.selectorWeight blocks_total_le (1 : Fin 3)
  (blocks.extendPoint blocks_total_le (1 : Fin 3) (#v[13] : Vector ℤ 1)) = 1

/-! ## The decomposition, evaluated -/

/-- A point of `ℚ ^ 3` off the cube, with no integer coordinate. -/
def offCube : Vector ℚ 3 := #v[1 / 2, 1 / 3, 1 / 5]

/-- The blocks' share of the stack at `offCube`. -/
def coveredPart : ℚ :=
  ∑ b : Fin blocks.n, blocks.selectorWeight blocks_total_le b offCube *
    eval₂Mle (tables b) (Int.castRingHom ℚ) (blocks.lowPoint blocks_total_le b offCube)

/-- The weight no block covers at `offCube`. -/
def uncoveredWeight : ℚ :=
  1 - ∑ b : Fin blocks.n, blocks.selectorWeight blocks_total_le b offCube

-- Pad 5: the blocks' share plus five times the uncovered weight.
#guard eval₂Mle (blocks.stackAt tables 3 5) (Int.castRingHom ℚ) offCube =
  coveredPart + 5 * uncoveredWeight
-- Pad 0: the blocks' share alone.
#guard eval₂Mle (blocks.stackAt tables 3 0) (Int.castRingHom ℚ) offCube = coveredPart
-- Mutation: with a nonzero pad, dropping the pad term is wrong.
#guard eval₂Mle (blocks.stackAt tables 3 5) (Int.castRingHom ℚ) offCube ≠ coveredPart
#guard eval₂Mle (blocks.stackAt tables 3 1) (Int.castRingHom ℚ) offCube ≠
  eval₂Mle (blocks.stackAt tables 3 0) (Int.castRingHom ℚ) offCube

end

end CompPolyTests.Stacking
