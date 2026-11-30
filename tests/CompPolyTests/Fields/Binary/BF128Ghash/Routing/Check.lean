/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPolyTests.Fields.Binary.BF128Ghash.Routing.Downstream
public meta import Lean.Compiler.IR.CompilerM
public meta import Lean.Compiler.IR.EmitUtil
public import CompPolyTests.Fields.Binary.BF128Ghash.Routing.Downstream

/-!
# GHASH operations compile to the two-limb kernel

`CompPolyTests.Fields.Binary.BF128Ghash.Routing.Downstream` imports only
`CompPoly.Fields.Binary.BF128Ghash.Impl` and instantiates generic folds at
`ConcreteBF128Ghash`. This module walks the compiled IR from each of those definitions,
following every function it calls. Each definition must reach its kernel
(`BF128Ghash.Fast.FastBF128Ghash.mul` for products, `BF128Ghash.squareFast` for squares and
`BF128Ghash.Fast.FastBF128Ghash.inv` for inverses), and none may reach the specification's
bit-vector multiplication, squaring or inversion. Squares name `squareFast` because the
compiler inlines `square` to a product, so a product kernel alone would not show that
`square_eq_squareFast` applied. A further check shows that squaring runs the dedicated
kernel, which calls no multiplication. Addition must never convert to limbs: it reaches no
`BF128Ghash.toFast`, `BF128Ghash.ofFast` or `BF128Ghash.Fast.FastBF128Ghash` declaration.
The `@[csimp]` lemmas of `CompPoly.Fields.Binary.BF128Ghash.Arithmetic` are what make the
kernel checks hold.

The checks cover the definitions in `Routing.Downstream`, not every call site.
-/

public meta section

namespace CompPolyTests.GhashRouting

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

/-- The specification's bit-vector kernels, which compiled code must not call. -/
def specKernels : List Name :=
  [``BF128Ghash.mul, ``BF128Ghash.square, ``BF128Ghash.invItohTsujii,
    ``BF128Ghash.reduce_clMul, ``BF128Ghash.fold_step, ``BinaryField.clMul,
    ``BinaryField.carryLessMul]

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
      throwError "{root} calls the specification kernel {n}"

run_meta do
  let mul := `BF128Ghash.Fast.FastBF128Ghash.mul
  let inv := `BF128Ghash.Fast.FastBF128Ghash.inv
  checkRoute ``ghashMul [mul]
  checkRoute ``ghashSquare [``BF128Ghash.squareFast]
  checkRoute ``ghashPow [mul]
  checkRoute ``ghashInv [inv]
  checkRoute ``ghashAdd []
  checkRoute ``ghashMulAdd [mul]
  checkRoute ``ghashAddSq [mul]
  checkRoute ``ghashMulInv [mul, inv]
  checkRoute ``ghashField [mul, inv]
  checkRoute ``ghashDiv [mul, inv]
  checkRoute ``ghashFieldDiv [mul, inv]
  checkRoute ``ghashZpow [mul, inv]
  checkRoute ``ghashProd [mul]

-- Addition never converts to limbs: it reaches no `toFast`, `ofFast` or `FastBF128Ghash`
-- declaration.
run_meta do
  let r := reachable (← getEnv) ``ghashAdd
  for n in r.toList do
    if n == ``BF128Ghash.toFast || n == ``BF128Ghash.ofFast ||
        (`BF128Ghash.Fast.FastBF128Ghash).isPrefixOf n then
      throwError "ghashAdd calls {n}; addition must not convert to the two-limb carrier"

-- Squaring spreads bits and calls no multiplication.
run_meta do
  let r := reachable (← getEnv) ``ghashSquare
  if r.contains `BF128Ghash.Fast.FastBF128Ghash.mul then
    throwError "ghashSquare calls the multiplication kernel"

-- A negative control: the specification's own compiled multiplication does reach its kernel,
-- so the walk would see a call to it.
run_meta do
  let r := reachable (← getEnv) ``BF128Ghash.mul
  unless r.contains ``BinaryField.carryLessMul || r.contains ``BinaryField.clMul do
    throwError "the IR walk did not find the specification kernel inside BF128Ghash.mul"

end CompPolyTests.GhashRouting
