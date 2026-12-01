/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Fields.Binary.Common.Word

/-!
# Deprecated names of the 64-bit carry-less kernels

The 64-bit carry-less word kernels and their correctness proofs moved to the
polynomial-free modules `CompPoly.Fields.Binary.Common.WordDefs` and
`CompPoly.Fields.Binary.Common.Word`, in the namespace `BinaryField`, so that every binary
field stored in machine words can share them. This module keeps the old
`BF128Ghash.Fast` names as deprecated aliases. Import `CompPoly.Fields.Binary.Common.Word`
and use the `BinaryField` names instead.
-/

public section

namespace BF128Ghash.Fast

@[deprecated (since := "2026-11-30")] alias bmul64 := BinaryField.bmul64
@[deprecated (since := "2026-11-30")] alias swapBits := BinaryField.swapBits
@[deprecated (since := "2026-11-30")] alias rev64 := BinaryField.rev64
@[deprecated (since := "2026-11-30")] alias bmul64Hi := BinaryField.bmul64Hi
@[deprecated (since := "2026-11-30")] alias spread32 := BinaryField.spread32
@[deprecated (since := "2026-11-30")] alias lowWord := BinaryField.lowWord
@[deprecated (since := "2026-11-30")] alias holeMask := BinaryField.holeMask
@[deprecated (since := "2026-11-30")] alias SwapMask := BinaryField.SwapMask

@[deprecated (since := "2026-11-30")] alias mul_mod_two_pow_eq_sum_clCount :=
  BinaryField.mul_mod_two_pow_eq_sum_clCount
@[deprecated (since := "2026-11-30")] alias holeMask_lt := BinaryField.holeMask_lt
@[deprecated (since := "2026-11-30")] alias testBit_holeMask := BinaryField.testBit_holeMask
@[deprecated (since := "2026-11-30")] alias testBit_and_holeMask :=
  BinaryField.testBit_and_holeMask
@[deprecated (since := "2026-11-30")] alias and_holeMask_lt := BinaryField.and_holeMask_lt
@[deprecated (since := "2026-11-30")] alias xor_and_holeMask := BinaryField.xor_and_holeMask
@[deprecated (since := "2026-11-30")] alias clCount_eq_zero_of_mod :=
  BinaryField.clCount_eq_zero_of_mod
@[deprecated (since := "2026-11-30")] alias clCount_le_fifteen := BinaryField.clCount_le_fifteen
@[deprecated (since := "2026-11-30")] alias testBit_mul_eq_testBit_carryLessMulNat :=
  BinaryField.testBit_mul_eq_testBit_carryLessMulNat
@[deprecated (since := "2026-11-30")] alias testBit_carryLessMulNat_holeMask_eq_false :=
  BinaryField.testBit_carryLessMulNat_holeMask_eq_false
@[deprecated (since := "2026-11-30")] alias testBit_mul_holeMask := BinaryField.testBit_mul_holeMask
@[deprecated (since := "2026-11-30")] alias toNat_hole0 := BinaryField.toNat_hole0
@[deprecated (since := "2026-11-30")] alias toNat_hole1 := BinaryField.toNat_hole1
@[deprecated (since := "2026-11-30")] alias toNat_hole2 := BinaryField.toNat_hole2
@[deprecated (since := "2026-11-30")] alias toNat_hole3 := BinaryField.toNat_hole3
@[deprecated (since := "2026-11-30")] alias toNat_bmul64 := BinaryField.toNat_bmul64
@[deprecated (since := "2026-11-30")] alias testBit_swapBits := BinaryField.testBit_swapBits
@[deprecated (since := "2026-11-30")] alias testBit_swapHalves := BinaryField.testBit_swapHalves
@[deprecated (since := "2026-11-30")] alias testBit_rev64 := BinaryField.testBit_rev64
@[deprecated (since := "2026-11-30")] alias rev64_xor := BinaryField.rev64_xor
@[deprecated (since := "2026-11-30")] alias clCount_rev64 := BinaryField.clCount_rev64
@[deprecated (since := "2026-11-30")] alias testBit_carryLessMulNat_of_le :=
  BinaryField.testBit_carryLessMulNat_of_le
@[deprecated (since := "2026-11-30")] alias toNat_bmul64Hi := BinaryField.toNat_bmul64Hi
@[deprecated (since := "2026-11-30")] alias lowWord_eq := BinaryField.lowWord_eq
@[deprecated (since := "2026-11-30")] alias testBit_spread32 := BinaryField.testBit_spread32

end BF128Ghash.Fast
