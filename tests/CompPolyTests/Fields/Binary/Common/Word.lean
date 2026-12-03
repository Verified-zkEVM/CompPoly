/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Fields.Binary.Common.Word
public import CompPoly.Fields.Binary.Common.Word

/-!
# 64-bit carry-less word kernels

The runtime module `Common.WordDefs` imports nothing, and the proofs in `Common.Word` import
no polynomial ring or quotient, so the fast binary-field kernels can import both. These checks
protect both boundaries and test the word kernels on fixed vectors. The expected values come
from an independent bitwise carry-less multiplication.
-/

public meta section

namespace CompPolyTests.Fields.Binary.Word

open BinaryField

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `CompPoly.Fields.Binary.Common.WordDefs
    | throwError "Common.WordDefs is not imported"
  for imp in env.header.moduleData[idx.toNat]!.imports do
    unless imp.module == `Init do
      throwError "Common.WordDefs imports {imp.module}"
  for name in env.header.moduleNames do
    if name == `CompPoly.Fields.Binary.Common ||
        name.toString.startsWith "Mathlib.Algebra.Polynomial" ||
        name.toString.startsWith "Mathlib.FieldTheory." ||
        name.toString.startsWith "Mathlib.RingTheory." then
      throwError "Common.Word imported polynomial modules: {name}"
  for name in #[`Polynomial, `AdjoinRoot] do
    if env.contains name then
      throwError "Common.Word exposed a polynomial declaration: {name}"
  if env.header.moduleNames.contains `CompPoly.Data.Nat.Bitwise then
    throwError "Common.Word imports CompPoly.Data.Nat.Bitwise"

-- Products: the low half from `bmul64`, the high half from `bmul64Hi`
#guard bmul64 3 3 = 5
#guard bmul64 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF = 0x5555555555555555
#guard bmul64Hi (rev64 0xFFFFFFFFFFFFFFFF) (rev64 0xFFFFFFFFFFFFFFFF) = 0x5555555555555555
#guard bmul64Hi (rev64 0x8000000000000000) (rev64 0x8000000000000000) = 0x4000000000000000
#guard bmul64Hi (rev64 1) (rev64 1) = 0

-- Bit reversal
#guard rev64 1 = 0x8000000000000000
#guard rev64 0x0123456789ABCDEF = 0xF7B3D591E6A2C480
#guard rev64 (rev64 0xDEADBEEFCAFEBABE) = 0xDEADBEEFCAFEBABE

-- Squaring spreads the bits of the low 32-bit half
#guard spread32 0xFFFFFFFF = 0x5555555555555555
#guard spread32 0x80000001 = 0x4000000000000001
#guard spread32 0xFFFFFFFF00000000 = 0
#guard spread32 0x0123ABCD = 0x0001040544455051

-- The low word of a natural number, below and above `2 ^ 64`
#guard lowWord (2 ^ 127 + 2 ^ 64 + 5) = 5
#guard lowWord (2 ^ 64 - 1) = 0xFFFFFFFFFFFFFFFF
#guard lowWord (2 ^ 63) = 0x8000000000000000
#guard lowWord (2 ^ 64) = 0

-- Statements the kernel proofs provide
example (x y : UInt64) : (bmul64 x y).toNat = carryLessMulNat x.toNat y.toNat 64 % 2 ^ 64 :=
  toNat_bmul64 x y
example (x y : UInt64) :
    (bmul64Hi (rev64 x) (rev64 y)).toNat = carryLessMulNat x.toNat y.toNat 64 >>> 64 :=
  toNat_bmul64Hi x y
example (n : ℕ) : lowWord n = n.toUInt64 := lowWord_eq n

end CompPolyTests.Fields.Binary.Word
