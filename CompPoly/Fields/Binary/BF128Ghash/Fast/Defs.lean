/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

`bmul64`, `rev64` and the Karatsuba multiplication over bit-reversed operands in
`FastBF128Ghash.mul` are adapted from `br_ghash_ctmul64` in `src/hash/ghash_ctmul64.c` of
BearSSL. Only the reduction is rewritten, for the non-reflected polynomial basis. BearSSL
carries the following notice.

Copyright (c) 2016 Thomas Pornin <pornin@bolet.org>

Permission is hereby granted, free of charge, to any person obtaining
a copy of this software and associated documentation files (the
"Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to
permit persons to whom the Software is furnished to do so, subject to
the following conditions:

The above copyright notice and this permission notice shall be
included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS
BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN
ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN
CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

/-!
# Fast GHASH arithmetic: runtime definitions (zero-import)

The runtime definitions of the two-limb GHASH carrier `FastBF128Ghash`. An element of
`GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)` is stored in the polynomial basis of
`ConcreteBF128Ghash`, split into two `UInt64` limbs: bit `i` of `lo` is the coefficient of
`X^i`, and bit `i` of `hi` is the coefficient of `X^(64 + i)`.

Multiplication is Karatsuba over the limbs. Each 64-by-64 carry-less product comes from
integer multiplications of operands with holes (`bmul64`, the method of BearSSL's
`ghash_ctmul64`): an operand masked to every fourth bit has room for the carries of a
product, so the integer product of two masked operands holds the parity of each
carry-less coefficient in the bits that the result mask keeps. `bmul64` returns the low
64 bits of a product. The high 64 bits are the low bits of the product of the
bit-reversed operands, reversed again and shifted right by one. A product is reduced by
folding its two high limbs with `X^128 = X^7 + X^2 + X + 1`.

Squaring needs no multiplication. The carry-less square of a word moves bit `i` to bit
`2 i`, so `spread32` spreads each 32-bit quarter of the limbs into one limb of the square,
and `reduce` folds the result.

`CompPoly.Fields.Binary.BF128Ghash.Fast.WordMul` proves the word kernels correct, and
`CompPoly.Fields.Binary.BF128Ghash.Fast.Kernel` proves that `mul` reduces the carry-less
product. `CompPoly.Fields.Binary.BF128Ghash.Fast.Square` proves that `square` agrees with the
carry-less square. `CompPoly.Fields.Binary.BF128Ghash.Arithmetic` proves that `mul` and `inv`
agree with the specification (`ofFast_mul` and `ofFast_inv`), and
`CompPoly.Fields.Binary.BF128Ghash.Fast.Basic` builds the field structure. This module has no
imports, so a native executable can link the kernel without compiling Mathlib to C.

## References

* Pornin, T., BearSSL, `src/hash/ghash_ctmul64.c`. https://bearssl.org/
-/

public section

namespace BF128Ghash.Fast

/-! ## 64-bit words -/

/-- The low 64 bits of the carry-less product of two words, from sixteen integer
multiplications of operands masked to every fourth bit. -/
@[inline] def bmul64 (x y : UInt64) : UInt64 :=
  let m0 : UInt64 := 0x1111111111111111
  let m1 : UInt64 := 0x2222222222222222
  let m2 : UInt64 := 0x4444444444444444
  let m3 : UInt64 := 0x8888888888888888
  let x0 := x &&& m0
  let x1 := x &&& m1
  let x2 := x &&& m2
  let x3 := x &&& m3
  let y0 := y &&& m0
  let y1 := y &&& m1
  let y2 := y &&& m2
  let y3 := y &&& m3
  let z0 := (x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)
  let z1 := (x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)
  let z2 := (x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)
  let z3 := (x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)
  (z0 &&& m0) ||| (z1 &&& m1) ||| (z2 &&& m2) ||| (z3 &&& m3)

/-- Exchange each bit selected by `m` with the bit `k` places above it. The result is a
permutation of `x` only when every bit moves: each bit is either selected by `m` and moves
up by `k`, or lies `k` places above a selected bit and moves down (`BF128Ghash.Fast.SwapMask`).
Other masks lose bits; for example `swapBits 1 1 0 = 0`. Every mask in `rev64` has this
property. -/
@[inline] def swapBits (x k m : UInt64) : UInt64 :=
  ((x >>> k) &&& m) ||| ((x &&& m) <<< k)

/-- Reverse the 64 bits of a word: bit `i` of the result is bit `63 - i` of `x`. -/
@[inline] def rev64 (x : UInt64) : UInt64 :=
  let x := swapBits x 1 0x5555555555555555
  let x := swapBits x 2 0x3333333333333333
  let x := swapBits x 4 0x0F0F0F0F0F0F0F0F
  let x := swapBits x 8 0x00FF00FF00FF00FF
  let x := swapBits x 16 0x0000FFFF0000FFFF
  (x >>> 32) ||| (x <<< 32)

/-- The high 64 bits of the carry-less product of `x` and `y`, given their bit reversals
`xr` and `yr`. -/
@[inline] def bmul64Hi (xr yr : UInt64) : UInt64 :=
  rev64 (bmul64 xr yr) >>> 1

/-- Spread the low 32 bits of a word to the even positions: bit `i` moves to bit `2 i`, and
the odd bits are zero. Each stage moves the upper half of every block up by half the block
size. -/
@[inline] def spread32 (x : UInt64) : UInt64 :=
  let x := x &&& 0x00000000FFFFFFFF
  let x := (x ||| x <<< 16) &&& 0x0000FFFF0000FFFF
  let x := (x ||| x <<< 8) &&& 0x00FF00FF00FF00FF
  let x := (x ||| x <<< 4) &&& 0x0F0F0F0F0F0F0F0F
  let x := (x ||| x <<< 2) &&& 0x3333333333333333
  (x ||| x <<< 1) &&& 0x5555555555555555

/-! ## The two-limb carrier -/

/-- The low 64 bits of `n`. When `n < 2 ^ 64` on a 64-bit platform it reads them through
`Nat.toUSize`, and otherwise through `Nat.toUInt64`. The guard matters: without GMP, the
runtime asserts that a large natural number passed to `Nat.toUSize` fits in a machine word.
With GMP, `Nat.toUInt64` on a natural number in `[2 ^ 63, 2 ^ 64)` builds temporary big
integers, while `Nat.toUSize` reads the word directly. `BF128Ghash.Fast.lowWord_eq` proves that
`lowWord` equals `Nat.toUInt64`. -/
@[inline] def lowWord (n : Nat) : UInt64 :=
  if System.Platform.numBits = 64 ∧ n < 2 ^ 64 then n.toUSize.toUInt64 else n.toUInt64

/-- An element of `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)` in the polynomial basis, as two
limbs: `lo` holds the coefficients of `X^0` to `X^63`, and `hi` those of `X^64` to
`X^127`. -/
structure FastBF128Ghash where
  /-- The coefficients of `X^0` to `X^63`. -/
  lo : UInt64
  /-- The coefficients of `X^64` to `X^127`. -/
  hi : UInt64
  deriving DecidableEq, Inhabited, Repr

namespace FastBF128Ghash

/-- Zero. -/
@[expose, inline] def zero : FastBF128Ghash := ⟨0, 0⟩

/-- One. -/
@[expose, inline] def one : FastBF128Ghash := ⟨1, 0⟩

/-- Addition is limbwise exclusive-or. -/
@[expose, inline] def add (a b : FastBF128Ghash) : FastBF128Ghash := ⟨a.lo ^^^ b.lo, a.hi ^^^ b.hi⟩

/-- Reduce the 256-bit carry-less product `w0 + w1 X^64 + w2 X^128 + w3 X^192` modulo
`X^128 + X^7 + X^2 + X + 1`. The limb `w3` folds into `w1` and `w2` through
`X^192 = (X^7 + X^2 + X + 1) X^64`, and then `w2` folds into `w0` and `w1`. -/
@[inline] def reduce (w0 w1 w2 w3 : UInt64) : FastBF128Ghash :=
  let w1 := w1 ^^^ w3 ^^^ (w3 <<< 1) ^^^ (w3 <<< 2) ^^^ (w3 <<< 7)
  let w2 := w2 ^^^ (w3 >>> 63) ^^^ (w3 >>> 62) ^^^ (w3 >>> 57)
  ⟨w0 ^^^ w2 ^^^ (w2 <<< 1) ^^^ (w2 <<< 2) ^^^ (w2 <<< 7),
    w1 ^^^ (w2 >>> 63) ^^^ (w2 >>> 62) ^^^ (w2 >>> 57)⟩

/-- Multiplication: Karatsuba over the limbs, with each 64-by-64 product from `bmul64` and
`bmul64Hi`, then `reduce`. -/
def mul (a b : FastBF128Ghash) : FastBF128Ghash :=
  let x0 := a.lo
  let x1 := a.hi
  let y0 := b.lo
  let y1 := b.hi
  let x0r := rev64 x0
  let x1r := rev64 x1
  let y0r := rev64 y0
  let y1r := rev64 y1
  let x2 := x0 ^^^ x1
  let y2 := y0 ^^^ y1
  let x2r := x0r ^^^ x1r
  let y2r := y0r ^^^ y1r
  let z0 := bmul64 x0 y0
  let z1 := bmul64 x1 y1
  let z2 := bmul64 x2 y2 ^^^ z0 ^^^ z1
  let z0h := bmul64Hi x0r y0r
  let z1h := bmul64Hi x1r y1r
  let z2h := bmul64Hi x2r y2r ^^^ z0h ^^^ z1h
  reduce z0 (z0h ^^^ z2) (z1 ^^^ z2h) z1h

/-- Squaring: spread each 32-bit quarter of the limbs into one limb of the carry-less square,
then `reduce`. -/
@[inline] def square (a : FastBF128Ghash) : FastBF128Ghash :=
  reduce (spread32 a.lo) (spread32 (a.lo >>> 32)) (spread32 a.hi) (spread32 (a.hi >>> 32))

/-- `a ^ (2 ^ k)`, by repeated squaring. -/
def powTwoPow (a : FastBF128Ghash) : Nat → FastBF128Ghash
  | 0 => a
  | k + 1 => powTwoPow (square a) k

/-- Inversion by the Itoh–Tsujii addition chain of `BF128Ghash.invItohTsujii`.
Zero maps to zero, and a nonzero `a` maps to `a ^ (2 ^ 128 - 2)`. -/
def inv (a : FastBF128Ghash) : FastBF128Ghash :=
  if a.lo == 0 && a.hi == 0 then zero else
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
    let u126 := mul (powTwoPow u63 63) u63
    let u127 := mul (powTwoPow u126 1) u1
    square u127

/-- `acc * base ^ n`, by binary exponentiation from the low bit of `n`. -/
def npowGo (acc base : FastBF128Ghash) (n : Nat) : FastBF128Ghash :=
  if n = 0 then acc
  else if n = 1 then mul acc base
  else npowGo (if n % 2 = 1 then mul acc base else acc) (square base) (n / 2)
termination_by n
decreasing_by omega

/-- `a ^ n`, by binary exponentiation. -/
@[inline] def npow (a : FastBF128Ghash) (n : Nat) : FastBF128Ghash := npowGo one a n

/-- Truncating constructor from `Nat`, low limb first. -/
@[expose] def ofNat (n : Nat) : FastBF128Ghash := ⟨UInt64.ofNat n, UInt64.ofNat (n >>> 64)⟩

/-- The polynomial-basis word of an element, as a natural number. -/
@[expose] def toNat (v : FastBF128Ghash) : Nat := v.lo.toNat + v.hi.toNat * 2 ^ 64

end FastBF128Ghash

end BF128Ghash.Fast
