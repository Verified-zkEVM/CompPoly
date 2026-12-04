/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Fields.Binary.Common.WordDefs

/-!
# Fast `GF(2^64)` arithmetic: runtime definitions (zero-import)

The runtime kernel behind `BF64`. An element of `GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)` is a
`UInt64` word whose bit `i` is the coefficient of `X^i`.

A product comes from the word kernels of `CompPoly.Fields.Binary.Common.WordDefs`:
`BinaryField.bmul64` gives the low 64 bits of the carry-less product, and
`BinaryField.bmul64Hi` of the bit-reversed operands gives the high 64 bits. `reduce` folds the
high word `hi` twice with `X^64 = X^4 + X^3 + X + 1`. The first fold adds
`foldLo hi = hi + hi X + hi X^3 + hi X^4` truncated to 64 bits, and leaves the four bits
`foldHi hi` that this product carries above bit 63. The second fold adds `foldLo (foldHi hi)`,
which fits in 64 bits. Squaring needs no multiplication: `BinaryField.spread32` spreads each
32-bit half of the word into one word of the carry-less square.

`CompPoly.Fields.Binary.BF64.Fast.Kernel` proves the kernel correct, and
`CompPoly.Fields.Binary.BF64.Impl` routes the compiled `BF64` operations through it with
`@[csimp]` lemmas. This module imports only the zero-import
`CompPoly.Fields.Binary.Common.WordDefs`, so a native executable can link the kernel without
compiling Mathlib to C.
-/

public section

namespace BF64.Fast

open BinaryField

/-- The low 64 bits of the product of `h` with `X^4 + X^3 + X + 1`. -/
@[inline] def foldLo (h : UInt64) : UInt64 := h ^^^ (h <<< 1) ^^^ (h <<< 3) ^^^ (h <<< 4)

/-- The bits of the product of `h` with `X^4 + X^3 + X + 1` above bit 63, shifted down by 64.
The result is below `2 ^ 4`. -/
@[inline] def foldHi (h : UInt64) : UInt64 := (h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60)

/-- Reduce the 128-bit carry-less product `lo + hi X^64` modulo `X^64 + X^4 + X^3 + X + 1`. -/
@[inline] def reduce (lo hi : UInt64) : UInt64 := lo ^^^ foldLo hi ^^^ foldLo (foldHi hi)

/-- Multiplication: the low and high words of the carry-less product, then `reduce`. -/
@[inline] def mul (a b : UInt64) : UInt64 :=
  reduce (bmul64 a b) (bmul64Hi (rev64 a) (rev64 b))

/-- Squaring: spread each 32-bit half of the word into one word of the carry-less square,
then `reduce`. -/
@[inline] def square (a : UInt64) : UInt64 := reduce (spread32 a) (spread32 (a >>> 32))

/-- `a ^ (2 ^ k)`, by repeated squaring. -/
def powTwoPow (a : UInt64) : Nat → UInt64
  | 0 => a
  | k + 1 => powTwoPow (square a) k

/-- Inversion by the Itoh–Tsujii addition chain of `BF64.invItohTsujii`. Zero maps to zero,
and a nonzero `a` maps to `a ^ (2 ^ 64 - 2)`. -/
def inv (a : UInt64) : UInt64 :=
  if a == 0 then 0 else
    let u1 := a
    let u2 := mul (powTwoPow u1 1) u1
    let u3 := mul (powTwoPow u2 1) u1
    let u6 := mul (powTwoPow u3 3) u3
    let u7 := mul (powTwoPow u6 1) u1
    let u14 := mul (powTwoPow u7 7) u7
    let u15 := mul (powTwoPow u14 1) u1
    let u30 := mul (powTwoPow u15 15) u15
    let u31 := mul (powTwoPow u30 1) u1
    let u62 := mul (powTwoPow u31 31) u31
    let u63 := mul (powTwoPow u62 1) u1
    mul u63 u63

/-- `acc * base ^ n`, by binary exponentiation from the low bit of `n`. -/
def npowGo (acc base : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then acc
  else if n = 1 then mul acc base
  else npowGo (if n % 2 = 1 then mul acc base else acc) (square base) (n / 2)
termination_by n
decreasing_by omega

/-- `a ^ n`, by binary exponentiation. -/
@[inline] def npow (a : UInt64) (n : Nat) : UInt64 := npowGo 1 a n

end BF64.Fast
