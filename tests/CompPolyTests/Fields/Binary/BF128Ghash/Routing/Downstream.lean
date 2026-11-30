/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Fields.Binary.BF128Ghash.Impl

/-!
# A downstream user of the GHASH field

This module imports only `CompPoly.Fields.Binary.BF128Ghash.Impl`, as a downstream library
would. It defines generic folds over `[Mul F] [Add F]`, `[Inv F]` and `[Field F]`, marked
`@[specialize]`, and instantiates them at `ConcreteBF128Ghash`. It also calls `*`, `+`, `⁻¹`,
`square` and `^` directly. `CompPolyTests.Fields.Binary.BF128Ghash.Routing.Check` inspects
the compiled code of these definitions.
-/

public section

namespace CompPolyTests.GhashRouting

open BF128Ghash

/-- A product-sum fold over any type with multiplication and addition. -/
@[specialize] def foldMulAdd {F : Type} [Mul F] [Add F] (xs : Array F) (init : F) : F :=
  xs.foldl (fun acc x ↦ acc * x + x) init

/-- A fold of products of inverses. -/
@[specialize] def foldMulInv {F : Type} [Mul F] [Inv F] (xs : Array F) (init : F) : F :=
  xs.foldl (fun acc x ↦ acc * x⁻¹) init

/-- A fold of sums of squares, written as products. -/
@[specialize] def foldAddSq {F : Type} [Mul F] [Add F] (xs : Array F) (init : F) : F :=
  xs.foldl (fun acc x ↦ acc + x * x) init

/-- A fold through the whole field dictionary: products, sums, inverses and powers. -/
@[specialize] def foldField {F : Type} [Field F] (xs : Array F) (init : F) : F :=
  xs.foldl (fun acc x ↦ acc * x + x⁻¹ + x ^ 2) init

/-- `foldMulAdd` at the GHASH field. -/
def ghashMulAdd (xs : Array ConcreteBF128Ghash) (init : ConcreteBF128Ghash) :
    ConcreteBF128Ghash :=
  foldMulAdd xs init

/-- `foldMulInv` at the GHASH field. -/
def ghashMulInv (xs : Array ConcreteBF128Ghash) (init : ConcreteBF128Ghash) :
    ConcreteBF128Ghash :=
  foldMulInv xs init

/-- `foldAddSq` at the GHASH field. -/
def ghashAddSq (xs : Array ConcreteBF128Ghash) (init : ConcreteBF128Ghash) :
    ConcreteBF128Ghash :=
  foldAddSq xs init

/-- `foldField` at the GHASH field. -/
def ghashField (xs : Array ConcreteBF128Ghash) (init : ConcreteBF128Ghash) :
    ConcreteBF128Ghash :=
  foldField xs init

/-- A direct product. -/
def ghashMul (a b : ConcreteBF128Ghash) : ConcreteBF128Ghash := a * b

/-- A direct sum. -/
def ghashAdd (a b : ConcreteBF128Ghash) : ConcreteBF128Ghash := a + b

/-- A direct inverse. -/
def ghashInv (a : ConcreteBF128Ghash) : ConcreteBF128Ghash := a⁻¹

/-- A direct named square. -/
def ghashSquare (a : ConcreteBF128Ghash) : ConcreteBF128Ghash := square a

/-- A direct power. -/
def ghashPow (a : ConcreteBF128Ghash) (n : ℕ) : ConcreteBF128Ghash := a ^ n

end CompPolyTests.GhashRouting
