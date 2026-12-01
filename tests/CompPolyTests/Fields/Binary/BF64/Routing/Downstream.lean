/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Fields.Binary.BF64

/-!
# A downstream user of `BF64`

This module imports only `CompPoly.Fields.Binary.BF64`, as a downstream library would. It
defines generic folds over `[Mul F] [Add F]`, `[Inv F]` and `[Field F]`, marked
`@[specialize]`, and instantiates them at `BF64` and at its cubic extension `BF64.Ext3`. It
also calls `*`, `+`, `⁻¹`, `/`, `BF64.powTwoPow`, `^` on natural and integer exponents, and
`Finset.prod` directly. `CompPolyTests.Fields.Binary.BF64.Routing.Check` inspects the
compiled code of these definitions.
-/

public section

namespace CompPolyTests.BF64Routing

/-- A product-sum fold over any type with multiplication and addition. -/
@[specialize] def foldMulAdd {F : Type} [Mul F] [Add F] (xs : Array F) (init : F) : F :=
  xs.foldl (fun acc x ↦ acc * x + x) init

/-- A fold of products of inverses. -/
@[specialize] def foldMulInv {F : Type} [Mul F] [Inv F] (xs : Array F) (init : F) : F :=
  xs.foldl (fun acc x ↦ acc * x⁻¹) init

/-- A fold through the whole field dictionary: products, sums, inverses and powers. -/
@[specialize] def foldField {F : Type} [Field F] (xs : Array F) (init : F) : F :=
  xs.foldl (fun acc x ↦ acc * x + x⁻¹ + x ^ 2) init

/-- Division through the `Field` dictionary. -/
@[specialize] def fieldDiv {F : Type} [Field F] (a b : F) : F := a / b

/-- `foldMulAdd` at `BF64`. -/
def bf64MulAdd (xs : Array BF64) (init : BF64) : BF64 := foldMulAdd xs init

/-- `foldMulInv` at `BF64`. -/
def bf64MulInv (xs : Array BF64) (init : BF64) : BF64 := foldMulInv xs init

/-- `foldField` at `BF64`. -/
def bf64Field (xs : Array BF64) (init : BF64) : BF64 := foldField xs init

/-- `fieldDiv` at `BF64`. -/
def bf64FieldDiv (a b : BF64) : BF64 := fieldDiv a b

/-- A direct product. -/
def bf64Mul (a b : BF64) : BF64 := a * b

/-- A direct sum. -/
def bf64Add (a b : BF64) : BF64 := a + b

/-- A direct inverse. -/
def bf64Inv (a : BF64) : BF64 := a⁻¹

/-- A direct named square. -/
def bf64Square (a : BF64) : BF64 := BF64.powTwoPow a 1

/-- A direct power. -/
def bf64Pow (a : BF64) (n : ℕ) : BF64 := a ^ n

/-- A direct quotient. -/
def bf64Div (a b : BF64) : BF64 := a / b

/-- A direct integer power. -/
def bf64Zpow (a : BF64) (n : ℤ) : BF64 := a ^ n

/-- A product over a finite set. -/
def bf64Prod (s : Finset ℕ) (f : ℕ → BF64) : BF64 := ∏ i ∈ s, f i

/-- A product in the cubic extension. -/
def ext3Mul (a b : BF64.Ext3) : BF64.Ext3 := a * b

/-- An inverse in the cubic extension. -/
def ext3Inv (a : BF64.Ext3) : BF64.Ext3 := a⁻¹

/-- `foldField` at the cubic extension. -/
def ext3Field (xs : Array BF64.Ext3) (init : BF64.Ext3) : BF64.Ext3 := foldField xs init

end CompPolyTests.BF64Routing
