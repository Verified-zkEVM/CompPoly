/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Fields.Binary.BF128Ghash.Fast.Square
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Square

/-!
# Fast GHASH kernel

The runtime module `Fast.Defs` imports nothing, and the kernel proofs in `Fast.Kernel` and
`Fast.Square` import no polynomial ring or quotient. The second boundary lets the specification
arithmetic import the kernel proofs. These checks protect both boundaries and test the word
kernels on fixed vectors. A further check keeps `CompPoly.Data.Nat.Bitwise`, which imports
`NNReal`, `ENNReal` and `Finsupp`, out of the kernel proofs. The expected values come from an independent bitwise carry-less
multiplication and reduction.
-/

public meta section

namespace CompPolyTests.GhashFastKernel

open BF128Ghash.Fast BinaryField

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
    | throwError "Fast.Defs is not imported"
  for imp in env.header.moduleData[idx.toNat]!.imports do
    unless imp.module == `Init do
      throwError "Fast.Defs imports {imp.module}"
  for name in env.header.moduleNames do
    if name == `CompPoly.Fields.Binary.Common ||
        name == `CompPoly.Fields.Binary.BF128Ghash.Arithmetic ||
        name == `CompPoly.Fields.Binary.BF128Ghash.Impl ||
        name == `CompPoly.Fields.Binary.BF128Ghash.Basic ||
        name == `CompPoly.Fields.Binary.BF128Ghash.Prelude ||
        name.toString.startsWith "Mathlib.Algebra.Polynomial" ||
        name.toString.startsWith "Mathlib.FieldTheory." ||
        name.toString.startsWith "Mathlib.RingTheory." then
      throwError "Fast.Kernel imported polynomial or certificate modules: {name}"
  for name in #[`Polynomial, `AdjoinRoot] do
    if env.contains name then
      throwError "Fast.Kernel exposed a polynomial declaration: {name}"
  if env.header.moduleNames.contains `CompPoly.Data.Nat.Bitwise then
    throwError "Fast.Kernel imports CompPoly.Data.Nat.Bitwise"

-- 64-bit words
#guard bmul64 3 3 = 5
#guard bmul64 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF = 0x5555555555555555
#guard bmul64Hi (rev64 0xFFFFFFFFFFFFFFFF) (rev64 0xFFFFFFFFFFFFFFFF) = 0x5555555555555555
#guard bmul64Hi (rev64 0x8000000000000000) (rev64 0x8000000000000000) = 0x4000000000000000
#guard bmul64Hi (rev64 1) (rev64 1) = 0
#guard rev64 1 = 0x8000000000000000
#guard rev64 0x0123456789ABCDEF = 0xF7B3D591E6A2C480
#guard rev64 (rev64 0xDEADBEEFCAFEBABE) = 0xDEADBEEFCAFEBABE

-- Reduction: `X^128` is `X^7 + X^2 + X + 1`, and `X^255` folds twice
#guard FastBF128Ghash.reduce 0 0 1 0 = ⟨0x87, 0⟩
#guard FastBF128Ghash.reduce 0 0 0 0x8000000000000000 = ⟨0x2049, 0x8000000000000000⟩

private def a : FastBF128Ghash := ⟨0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF⟩
private def b : FastBF128Ghash := ⟨0x123456789ABCDEF0, 0xFEDCBA9876543210⟩
private def ones : FastBF128Ghash := ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF⟩
private def top : FastBF128Ghash := ⟨0, 0x8000000000000000⟩

-- Products: zero, one, the reduction boundary and high bits
#guard a.mul FastBF128Ghash.zero = FastBF128Ghash.zero
#guard a.mul FastBF128Ghash.one = a
#guard FastBF128Ghash.one.mul b = b
#guard top.mul ⟨2, 0⟩ = ⟨0x87, 0⟩
#guard (FastBF128Ghash.mk 0 1).mul (FastBF128Ghash.mk 0 1) = ⟨0x87, 0⟩
#guard top.mul top = FastBF128Ghash.reduce 0 0 0 0x4000000000000000
#guard (top.mul top).toNat = 0xc0000000000000000000000000001067
#guard (ones.mul ones).toNat = 0x5555555555555555555555555555402f
#guard a.mul b = ⟨0x37aaf190e789c934, 0xc017687a48cb008a⟩
#guard a.mul b = b.mul a
#guard a.square = ⟨0xb120aa26dc58c27f, 0x51d15ac23da9329f⟩
#guard (FastBF128Ghash.mk 3 0).mul ⟨3, 0⟩ = ⟨5, 0⟩

-- Squaring spreads the bits of each 32-bit quarter
#guard spread32 0xFFFFFFFF = 0x5555555555555555
#guard spread32 0x80000001 = 0x4000000000000001
#guard spread32 0xFFFFFFFF00000000 = 0
#guard spread32 0x0123ABCD = 0x0001040544455051
#guard lowWord (2 ^ 127 + 2 ^ 64 + 5) = 5
#guard lowWord (2 ^ 64 - 1) = 0xFFFFFFFFFFFFFFFF
#guard lowWord (2 ^ 63) = 0x8000000000000000
#guard lowWord (2 ^ 64) = 0
#guard a.square = a.mul a
#guard b.square = b.mul b
#guard ones.square = ones.mul ones
#guard top.square = top.mul top
#guard (FastBF128Ghash.mk 0x80000000 0x80000000).square =
  (FastBF128Ghash.mk 0x80000000 0x80000000).mul ⟨0x80000000, 0x80000000⟩

-- Inversion, including zero
#guard a.inv = ⟨0x9ef09806297a1353, 0x589b186ec34fde68⟩
#guard a.mul a.inv = FastBF128Ghash.one
#guard (FastBF128Ghash.ofNat 2).inv.toNat = 0x80000000000000000000000000000043
#guard FastBF128Ghash.zero.inv = FastBF128Ghash.zero
#guard FastBF128Ghash.one.inv = FastBF128Ghash.one

-- Powers
#guard a.npow 0 = FastBF128Ghash.one
#guard a.npow 1 = a
#guard a.npow 2 = a.square
#guard a.npow 5 = (((a.mul a).mul a).mul a).mul a
#guard a.npow (2 ^ 128 - 2) = a.inv
#guard a.npow (2 ^ 128 - 1) = FastBF128Ghash.one

-- Addition
#guard a.add a = FastBF128Ghash.zero
#guard (a.add b).toNat = a.toNat ^^^ b.toNat

-- Statements the kernel proofs provide
example (a b : FastBF128Ghash) :
    (FastBF128Ghash.mul a b).toNat = ghashReduceNat (carryLessMulNat a.toNat b.toNat 128) :=
  FastBF128Ghash.toNat_mul a b
example (a : FastBF128Ghash) :
    (FastBF128Ghash.square a).toNat = ghashReduceNat (carryLessMulNat a.toNat a.toNat 128) :=
  FastBF128Ghash.toNat_square a
example (x y : UInt64) : (bmul64 x y).toNat = carryLessMulNat x.toNat y.toNat 64 % 2 ^ 64 :=
  toNat_bmul64 x y

end CompPolyTests.GhashFastKernel
