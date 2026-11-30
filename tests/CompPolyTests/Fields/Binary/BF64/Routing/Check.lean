/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPolyTests.Fields.Binary.BF64.Routing.Downstream
public meta import Lean.Compiler.IR.CompilerM
public meta import Lean.Compiler.IR.EmitUtil
public import CompPolyTests.Fields.Binary.BF64.Routing.Downstream

/-!
# `BF64` operations compile to the word kernel

`CompPolyTests.Fields.Binary.BF64.Routing.Downstream` imports only
`CompPoly.Fields.Binary.BF64` and instantiates generic folds at `BF64` and `BF64.Ext3`. This
module walks the compiled IR from each of those definitions, following every function it
calls. Each definition must reach its kernel: `BF64.mulFast` for products, which runs
`BF64.Fast.mul` inline, `BF64.Fast.powTwoPow` for squares, `BF64.Fast.inv` for inverses and
`BF64.Fast.npowGo` for powers. None may reach the specification's bit-vector product, its
reduction, or the specification's repeated squaring, inversion or binary exponentiation. A
further check shows that squaring calls no multiplication kernel. The `@[csimp]` lemmas of
`CompPoly.Fields.Binary.BF64.Impl` are what make the kernel checks hold.

The checks cover the definitions in `Routing.Downstream`, not every call site.
-/

public meta section

namespace CompPolyTests.BF64Routing

open Lean IR

/-- Every function reachable in compiled IR from `root`. -/
partial def reachable (env : Environment) (root : Name) : NameSet :=
  go [root] {}
where
  go : List Name → NameSet → NameSet
    | [], seen => seen
    | n :: rest, seen =>
      if seen.contains n then go rest seen else
        let seen := seen.insert n
        match findEnvDecl env n with
        | some d => go ((collectUsedDecls env [d]).toList ++ rest) seen
        | none => go rest seen

/-- The specification's bit-vector operations, which compiled code must not call. -/
def specKernels : List Name :=
  [``BF64.mul, ``BF64.powTwoPow, ``BF64.invItohTsujii, ``BF64.npow, ``npowBinRec,
    ``BF64.reduce, ``BF64.foldStep, ``BinaryField.carryLessMul]

/-- Check that `root` reaches each of `required` and none of `specKernels`. -/
def checkRoute (root : Name) (required : List Name) : CoreM Unit := do
  let env ← getEnv
  unless (findEnvDecl env root).isSome do
    throwError "no compiled IR for {root}"
  let r := reachable env root
  for n in required do
    unless r.contains n do
      throwError "{root} does not call {n}"
  for n in specKernels do
    if r.contains n then
      throwError "{root} calls the specification operation {n}"

run_meta do
  let mul := ``BF64.mulFast
  let sq := `BF64.Fast.powTwoPow
  let inv := `BF64.Fast.inv
  let pow := `BF64.Fast.npowGo
  checkRoute ``bf64Mul [mul]
  checkRoute ``bf64Square [sq]
  checkRoute ``bf64Pow [pow]
  checkRoute ``bf64Inv [inv]
  checkRoute ``bf64Add []
  checkRoute ``bf64MulAdd [mul]
  checkRoute ``bf64MulInv [mul, inv]
  checkRoute ``bf64Field [mul, inv, pow]
  checkRoute ``bf64Div [mul, inv]
  checkRoute ``bf64FieldDiv [mul, inv]
  checkRoute ``bf64Zpow [pow, inv]
  checkRoute ``bf64Prod [mul]
  checkRoute ``ext3Mul [mul]
  checkRoute ``ext3Inv [mul, inv]
  checkRoute ``ext3Field [mul, inv]

-- Squaring spreads bits and calls no multiplication kernel.
run_meta do
  let r := reachable (← getEnv) ``bf64Square
  if r.contains ``BF64.mulFast || r.contains `BF64.Fast.mul then
    throwError "bf64Square calls the multiplication kernel"

-- A negative control: the specification's own compiled multiplication does reach the
-- bit-vector product, so the walk would see a call to it.
run_meta do
  let r := reachable (← getEnv) ``BF64.mul
  unless r.contains ``BinaryField.carryLessMul do
    throwError "the IR walk did not find the bit-vector product inside BF64.mul"

end CompPolyTests.BF64Routing
