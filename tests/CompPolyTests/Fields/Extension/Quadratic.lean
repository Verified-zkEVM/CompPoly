/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CompPoly Contributors
-/
module

public meta import CompPoly.Fields.KoalaBear.Ext4
public import CompPoly.Fields.KoalaBear.Ext4
public import Mathlib.Tactic.ReduceModChar

/-!
# Degree-two fast-path tests over KoalaBear

At degree two, compiled code multiplies by Karatsuba (`Ext.mulQuad`) and inverts in a field
through the norm (`Ext.invQuad`). These checks compare both with the generic paths they
replace, over a base field of odd characteristic:

* `x * y` against the table-driven `Ext.mulTbl`, for the modulus `X^2 + 11·X + 7`, whose linear
  coefficient is nonzero. This needs no field structure.
* `x⁻¹` against the Fermat candidate `Ext.inv`, in the field `KoalaBear[X] / (X^2 - 3)`.

`CompPolyTests/Fields/Binary/BF64/Ext2.lean` runs the same comparisons in characteristic two.
-/

public meta section

namespace CompPolyTests.Fields.Extension.Quadratic

open CompPoly.Extension KoalaBear Polynomial

/-- One step of a 64-bit linear congruential generator (Knuth's MMIX constants). -/
private def lcgStep (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

/-- `n` pseudo-random coefficient pairs from the seed `s`. -/
private def randomPairs : ℕ → UInt64 → List (Field × Field)
  | 0, _ => []
  | n + 1, s =>
    let s1 := lcgStep s
    let s2 := lcgStep s1
    ((s1.toNat : Field), (s2.toNat : Field)) :: randomPairs n s2

/-- Thirty-two pseudo-random pairs, plus pairs with a zero coordinate. -/
private def pairs : List (Field × Field) :=
  randomPairs 32 0x2026113000000002 ++ [(0, 0), (1, 0), (0, 1), (0, -1), (-1, 5)]

/-! ## Multiplication with a nonzero linear coefficient -/

/-- The modulus `X^2 + 11·X + 7`. No irreducibility is claimed. -/
private def mixedParams : ExtensionParams Field where
  d := 2
  two_le := le_rfl
  lower := #v[7, 11]
  q := fieldSize

private def mixed (p : Field × Field) : Ext mixedParams := Ext.ofVector #v[p.1, p.2]

#guard pairs.all fun a => pairs.all fun b =>
  mixed a * mixed b == Ext.mulTbl (mixed a) (mixed b)

-- The defining relation `X^2 = -7 - 11·X`.
#guard (Ext.gen : Ext mixedParams) * Ext.gen == Ext.ofVector #v[-7, -11]

/-! ## Inversion in `KoalaBear[X] / (X^2 - 3)` -/

/-- The base-field cardinality as a numeral, for `reduce_mod_char`. -/
private abbrev qNum : ℕ := 2130706433

/-- The parameters of `KoalaBear[X] / (X^2 - 3)`. -/
private def quadParams : BinomialParams Field where
  d := 2
  W := 3
  two_le := le_rfl
  q := fieldSize

private instance : Fact (Nat.card Field = quadParams.toExtensionParams.q) :=
  ⟨by rw [Nat.card_eq_fintype_card]; exact ZMod.card _⟩

/-- `X^2 - 3` is irreducible: `3` is not a square, by Euler's criterion in Rabin's form. -/
private theorem quadParams_poly_irreducible : Irreducible quadParams.poly := by
  rw [BinomialParams.poly, show quadParams.d = 2 from rfl, show quadParams.W = 3 from rfl]
  refine irreducible_X_pow_sub_C (q := qNum) (ZMod.card _) (by norm_num) (by decide)
    (by norm_num) ?_ ?_ ?_
  · intro ℓ hℓ
    rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hℓ
    subst hℓ
    norm_num
  · show (3 : ZMod qNum) ^ ((qNum ^ 2 - 1) / 2) = 1
    reduce_mod_char
  · intro ℓ hℓ
    rw [Nat.prime_two.primeFactors, Finset.mem_singleton] at hℓ
    subst hℓ
    show (3 : ZMod qNum) ^ ((qNum ^ 1 - 1) / 2) ≠ 1
    reduce_mod_char
    decide

private instance : Fact (Irreducible quadParams.toExtensionParams.poly) :=
  ⟨quadParams.toExtensionParams_poly ▸ quadParams_poly_irreducible⟩

private abbrev Quad : Type := Ext quadParams.toExtensionParams

private def quad (p : Field × Field) : Quad := Ext.ofVector #v[p.1, p.2]

-- The fast inverse agrees with Fermat inversion, and inverts.
#guard pairs.all fun a => (quad a)⁻¹ == Ext.inv (quad a)
#guard pairs.all fun a => quad a == 0 || quad a * (quad a)⁻¹ == 1
#guard (0 : Quad)⁻¹ == 0

-- `(a + b·X)⁻¹ = (a - b·X) / (a^2 - 3·b^2)` when `X^2 = 3`; at `a = 1`, `b = 1` the norm is `-2`.
#guard (quad (1, 1))⁻¹ == quad ((-2 : Field)⁻¹, -(-2 : Field)⁻¹)

end CompPolyTests.Fields.Extension.Quadratic
