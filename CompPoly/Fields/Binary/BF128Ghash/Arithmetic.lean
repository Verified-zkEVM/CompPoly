/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Dimitris Mitsios
-/
module

import all CompPoly.Fields.Binary.BF128Ghash.Fast.Defs
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Square
public import CompPoly.Fields.Binary.Common.Arithmetic
public import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.NormNum

/-!
# GHASH polynomial-basis arithmetic

The nominal carrier stores 128 polynomial coefficients, with bit `i` representing `X^i`, in
the two `UInt64` limbs of `Fast.FastBF128Ghash`: `ofFast` is its constructor and `toFast` its
projection. Compiled code therefore passes an element as one object with two machine words,
not as a 128-bit bignum. `ConcreteBF128Ghash.toBitVec` and `ofBitVec` read and write the
coordinates as a `BitVec 128`, and the specification operations are stated on those bit
vectors. Multiplication folds the full carry-less product modulo
`X^128 + X^7 + X^2 + X + 1`. Inversion uses repeated squaring and a fixed addition chain,
sending zero to zero. These operations and the explicit word maps require no irreducibility
certificate.

Addition is limbwise exclusive-or. Compiled code computes multiplication, squaring, repeated
squaring and inversion on the two-limb kernel of `CompPoly.Fields.Binary.BF128Ghash.Fast.Defs`.
The `@[csimp]` lemmas `mul_eq_mulFast`, `square_eq_squareFast`, `powTwoPow_eq_powTwoPowFast`
and `invItohTsujii_eq_invFast` replace each specification operation by the kernel applied to
the stored limbs, so compiled code converts nothing. Each lemma precedes the first definition
or instance that calls its operation, so the compiled instances call the kernel too. A
function that reaches these operations through an instance, or through a generic function
specialized at `ConcreteBF128Ghash`, therefore runs the kernel. The kernel's correctness
proofs (`BF128Ghash.Fast.FastBF128Ghash.toNat_mul` and
`BF128Ghash.Fast.FastBF128Ghash.toNat_square`) import no polynomial ring.
`CompPoly.Fields.Binary.BF128Ghash.Impl` routes natural and integer powers in the same way.

`CompPoly.Fields.Binary.BF128Ghash.Impl` proves correspondence with the polynomial quotient
and supplies the canonical ring and field instances. The coordinates here describe
polynomial coefficients; byte and wire formats require an explicit conversion.

## References

* Dworkin, M., *Recommendation for Block Cipher Modes of Operation: Galois/Counter Mode
  (GCM) and GMAC*, NIST SP 800-38D.
  https://nvlpubs.nist.gov/nistpubs/Legacy/SP/nistspecialpublication800-38d.pdf
-/

@[expose] public section

namespace BF128Ghash

open BitVec BinaryField

/-- An element of `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)` in a polynomial basis, stored as
the two limbs of `Fast.FastBF128Ghash`: bit `i` of `lo` is the coefficient of `X^i`, and bit
`i` of `hi` is the coefficient of `X^(64 + i)`. -/
structure ConcreteBF128Ghash where
  /-- The element with the given two polynomial-basis limbs. -/
  ofFast ::
  /-- The two polynomial-basis limbs, low limb first. -/
  toFast : Fast.FastBF128Ghash
  deriving DecidableEq, BEq

export ConcreteBF128Ghash (ofFast toFast)

/-- The polynomial-basis coordinates: bit `i` is the coefficient of `X^i`. -/
def ConcreteBF128Ghash.toBitVec (a : ConcreteBF128Ghash) : BitVec 128 :=
  BitVec.ofNatLT a.toFast.toNat (Fast.FastBF128Ghash.toNat_lt a.toFast)

/-- Construct a field element from its polynomial-basis coordinates. -/
def ofBitVec (a : BitVec 128) : ConcreteBF128Ghash := ofFast (Fast.FastBF128Ghash.ofNat a.toNat)

/-- The coordinates and the limbs denote the same natural number. -/
@[simp] theorem toNat_toBitVec (a : ConcreteBF128Ghash) : a.toBitVec.toNat = a.toFast.toNat :=
  rfl

/-- The coordinates of an element built from limbs. -/
theorem toNat_ofFast (v : Fast.FastBF128Ghash) : (ofFast v).toBitVec.toNat = v.toNat := rfl

/-- The limbs of an element built from its coordinates. -/
@[simp] theorem toFast_ofBitVec (a : BitVec 128) :
    (ofBitVec a).toFast = Fast.FastBF128Ghash.ofNat a.toNat := rfl

/-- The limbs of an element, as a natural number, are its coordinates. -/
theorem toNat_toFast (a : ConcreteBF128Ghash) : (toFast a).toNat = a.toBitVec.toNat := rfl

/-- Reading the coordinates of a constructed element recovers the input word. -/
@[simp] theorem toBitVec_ofBitVec (a : BitVec 128) : (ofBitVec a).toBitVec = a :=
  BitVec.eq_of_toNat_eq (by
    rw [toNat_toBitVec, toFast_ofBitVec, Fast.FastBF128Ghash.toNat_ofNat,
      Nat.mod_eq_of_lt a.isLt])

/-- Reconstructing an element from its coordinates recovers that element. -/
@[simp] theorem ofBitVec_toBitVec (a : ConcreteBF128Ghash) : ofBitVec a.toBitVec = a := by
  rw [ofBitVec, toNat_toBitVec, Fast.FastBF128Ghash.ofNat_toNat]

@[simp] theorem ofFast_toFast (a : ConcreteBF128Ghash) : ofFast (toFast a) = a := rfl

@[simp] theorem toFast_ofFast (v : Fast.FastBF128Ghash) : toFast (ofFast v) = v := rfl

/-- The limbs uniquely determine a field element. -/
theorem toFast_injective : Function.Injective toFast := fun a b h ↦ by
  rw [← ofFast_toFast a, h, ofFast_toFast]

/-- Polynomial-basis coordinates uniquely determine a field element. -/
theorem toBitVec_injective : Function.Injective ConcreteBF128Ghash.toBitVec := fun a b h ↦ by
  rw [← ofBitVec_toBitVec a, h, ofBitVec_toBitVec]

/-- Elements with equal polynomial-basis coordinates are equal. -/
@[ext] theorem ConcreteBF128Ghash.ext {a b : ConcreteBF128Ghash}
    (h : a.toBitVec = b.toBitVec) : a = b := toBitVec_injective h

/-- The equivalence between field elements and their polynomial-basis coordinates. -/
def equivBitVec : ConcreteBF128Ghash ≃ BitVec 128 where
  toFun := ConcreteBF128Ghash.toBitVec
  invFun := ofBitVec
  left_inv := ofBitVec_toBitVec
  right_inv := toBitVec_ofBitVec

instance : LawfulBEq ConcreteBF128Ghash where
  eq_of_beq {a b} h := toFast_injective (eq_of_beq h)
  rfl {a} := by
    change (a.toFast == a.toFast) = true
    exact BEq.rfl

instance : Repr ConcreteBF128Ghash := ⟨fun a prec => reprPrec a.toBitVec prec⟩

/-- Folding Constant R = X^7 + X^2 + X + 1.
  Since P = X^128 + R, we have X^128 ≡ R (mod P). -/
def R_val : B128 := 135#128

/-- Replace the high half of a 256-bit polynomial word by its product with
`X^7 + X^2 + X + 1`, then XOR the low half into the result. -/
def fold_step (prod : B256) : B256 :=
  let h := prod.extractLsb 255 128
  let l := prod.extractLsb 127 0
  clMul h R_val ^^^ (to256 l)

/-- Reduce a 256-bit polynomial word modulo `X^128 + X^7 + X^2 + X + 1` using two
folds, then retain its low 128 bits. -/
def reduce_clMul (prod : B256) : B128 :=
  let acc := fold_step prod
  let res := fold_step acc
  res.extractLsb 127 0

/-! ### The two-limb kernel -/

/-- One fold is `Fast.ghashFoldNat` of the high half, added to the low half. -/
theorem toNat_fold_step (V : B256) :
    (fold_step V).toNat = Fast.ghashFoldNat (V.toNat >>> 128) ^^^ V.toNat % 2 ^ 128 := by
  have hV : V.toNat >>> 128 < 2 ^ 128 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact V.isLt)
  have hR : R_val.toNat = 135 := rfl
  simp only [fold_step, BitVec.toNat_xor, to256_toNat, BitVec.extractLsb_toNat, toNat_clMul, hR,
    Nat.reduceSub, Nat.reduceAdd, Nat.shiftRight_zero, Nat.mod_eq_of_lt hV,
    Fast.carryLessMulNat_135 hV]

/-- The reduction is `Fast.ghashReduceNat` on the word's natural number. -/
theorem toNat_reduce_clMul (V : B256) : (reduce_clMul V).toNat = Fast.ghashReduceNat V.toNat := by
  simp only [reduce_clMul, BitVec.extractLsb_toNat, toNat_fold_step, Nat.reduceSub, Nat.reduceAdd,
    Nat.shiftRight_zero, Fast.ghashReduceNat]

/-- The limbs are the truncating split of the coordinates. -/
theorem toFast_eq_ofNat (a : ConcreteBF128Ghash) :
    toFast a = Fast.FastBF128Ghash.ofNat a.toBitVec.toNat :=
  (Fast.FastBF128Ghash.ofNat_toNat _).symm

theorem ofFast_eq_iff (v : Fast.FastBF128Ghash) (a : ConcreteBF128Ghash) :
    ofFast v = a ↔ v.toNat = a.toBitVec.toNat := by
  constructor
  · rintro rfl
    rfl
  · intro h
    exact toFast_injective (Fast.FastBF128Ghash.toNat_injective h)

section AddCommGroupInstance

instance : Zero ConcreteBF128Ghash where zero := ofFast Fast.FastBF128Ghash.zero
instance : One ConcreteBF128Ghash where one := ofFast Fast.FastBF128Ghash.one
instance : Inhabited ConcreteBF128Ghash := ⟨0⟩

/-- Addition is limbwise exclusive-or. -/
instance : Add ConcreteBF128Ghash where
  add a b := ofFast (Fast.FastBF128Ghash.add a.toFast b.toFast)

instance : Neg ConcreteBF128Ghash where neg a := a

/-- Subtraction is addition in characteristic two. -/
instance : Sub ConcreteBF128Ghash where
  sub a b := ofFast (Fast.FastBF128Ghash.add a.toFast b.toFast)

/-- Zero has every polynomial-basis coefficient equal to zero. -/
@[simp] theorem toBitVec_zero : (0 : ConcreteBF128Ghash).toBitVec = 0#128 := rfl

/-- One has only its constant coefficient equal to one. -/
@[simp] theorem toBitVec_one : (1 : ConcreteBF128Ghash).toBitVec = 1#128 := rfl

/-- The limbs of a sum are the limbwise exclusive-or of the limbs. -/
@[simp] theorem toFast_add (a b : ConcreteBF128Ghash) :
    (a + b).toFast = Fast.FastBF128Ghash.add a.toFast b.toFast := rfl

/-- Addition is coefficientwise exclusive-or in the polynomial basis. -/
@[simp] theorem toBitVec_add (a b : ConcreteBF128Ghash) :
    (a + b).toBitVec = a.toBitVec ^^^ b.toBitVec :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_xor, toNat_toBitVec, toFast_add, Fast.FastBF128Ghash.toNat_add]
    rfl)

/-- Addition is the exclusive-or of the coordinates. -/
theorem add_eq_ofBitVec (a b : ConcreteBF128Ghash) :
    a + b = ofBitVec (a.toBitVec ^^^ b.toBitVec) :=
  toBitVec_injective (by rw [toBitVec_add, toBitVec_ofBitVec])

/-- Multiply by reducing the carry-less product of the polynomial-basis words. -/
def mul (a b : ConcreteBF128Ghash) : ConcreteBF128Ghash :=
  ofBitVec (reduce_clMul (clMul a.toBitVec b.toBitVec))

/-- Multiplication on the two-limb kernel. Compiled code runs this in place of `mul`. -/
def mulFast (a b : ConcreteBF128Ghash) : ConcreteBF128Ghash :=
  ofFast (Fast.FastBF128Ghash.mul (toFast a) (toFast b))

/-- The kernel multiplies as the specification does. -/
theorem ofFast_mul (u v : Fast.FastBF128Ghash) :
    ofFast (Fast.FastBF128Ghash.mul u v) = mul (ofFast u) (ofFast v) := by
  simp only [ofFast_eq_iff, mul, toBitVec_ofBitVec, toNat_reduce_clMul, toNat_clMul, toNat_ofFast,
    Fast.FastBF128Ghash.toNat_mul]

@[csimp] theorem mul_eq_mulFast : @mul = @mulFast := by
  funext a b
  rw [mulFast, ofFast_mul, ofFast_toFast, ofFast_toFast]

instance : Mul ConcreteBF128Ghash where mul := mul

/-- The product coordinates are the reduced carry-less product of the input coordinates. -/
@[simp] theorem toBitVec_mul (a b : ConcreteBF128Ghash) :
    (a * b).toBitVec = reduce_clMul (clMul a.toBitVec b.toBitVec) := toBitVec_ofBitVec _

/-- The limbs of a product are the kernel's product of the limbs. -/
@[simp] theorem toFast_mul (a b : ConcreteBF128Ghash) :
    (a * b).toFast = Fast.FastBF128Ghash.mul a.toFast b.toFast := by
  show (mul a b).toFast = _
  rw [mul_eq_mulFast, mulFast]

-- -----------------------------------------------------------------------------
-- 4. AddCommGroup Instance
-- -----------------------------------------------------------------------------

lemma add_assoc (a b c : ConcreteBF128Ghash) : a + b + c = a + (b + c) := by
  apply ConcreteBF128Ghash.ext
  simp only [toBitVec_add]
  exact BitVec.xor_assoc a.toBitVec b.toBitVec c.toBitVec

lemma add_comm (a b : ConcreteBF128Ghash) : a + b = b + a := by
  apply ConcreteBF128Ghash.ext
  simp only [toBitVec_add]
  exact BitVec.xor_comm a.toBitVec b.toBitVec

lemma add_zero (a : ConcreteBF128Ghash) : a + 0 = a := by
  apply ConcreteBF128Ghash.ext
  rw [toBitVec_add, toBitVec_zero]
  exact BitVec.xor_zero

lemma zero_add (a : ConcreteBF128Ghash) : 0 + a = a := by
  rw [add_comm]
  exact add_zero a

lemma neg_add_cancel (a : ConcreteBF128Ghash) : -a + a = 0 := by
  apply ConcreteBF128Ghash.ext
  rw [toBitVec_add, toBitVec_zero]
  exact BitVec.xor_self

lemma add_self_cancel (a : ConcreteBF128Ghash) : a + a = 0 := by
  apply ConcreteBF128Ghash.ext
  rw [toBitVec_add, toBitVec_zero]
  exact BitVec.xor_self

lemma nsmul_succ (n : ℕ) (x : ConcreteBF128Ghash) :
    (if (n + 1) % 2 = 0 then (0 : ConcreteBF128Ghash) else x)
    = (if n % 2 = 0 then (0 : ConcreteBF128Ghash) else x) + x := by
  have h_mod : (n + 1) % 2 = (n % 2 + 1) % 2 := Nat.add_mod n 1 2
  by_cases h : n % 2 = 0
  · rw [h, Nat.zero_add] at h_mod
    rw [h]; simp only [↓reduceIte]
    have h_mod: (n + 1) % 2 = 1 := by omega
    rw [h_mod]; simp only [one_ne_zero, ↓reduceIte]
    exact (zero_add x).symm
  · have h1 : n % 2 = 1 := by
      have := Nat.mod_two_eq_zero_or_one n
      exact Nat.mod_two_ne_zero.mp h
    rw [h1] at h_mod ⊢
    have h_mod: (n + 1) % 2 = 0 := by omega
    rw [h_mod]; simp only [↓reduceIte, one_ne_zero]
    exact (add_self_cancel x).symm

lemma zsmul_succ (n : ℕ) (x : ConcreteBF128Ghash) :
    (if (n + 1 : ℤ) % 2 = 0 then (0 : ConcreteBF128Ghash) else x)
    = (if (n : ℤ) % 2 = 0 then (0 : ConcreteBF128Ghash) else x) + x := by
  norm_cast
  exact nsmul_succ n x

lemma int_neg_mod_two (n : ℤ) : (-n) % 2 = n % 2 := by
  simp only [Int.neg_emod_two]

lemma zsmul_neg (n : ℕ) (x : ConcreteBF128Ghash) :
    (if (Int.negSucc n) % 2 = 0 then (0 : ConcreteBF128Ghash) else x)
    = -(if (n + 1 : ℤ) % 2 = 0 then (0 : ConcreteBF128Ghash) else x) := by
  have h_neg : Int.negSucc n = - (n + 1 : ℤ) := rfl
  rw [h_neg]
  rw [int_neg_mod_two (n + 1)]
  rfl

/-- In characteristic 2, `n • x = x` if `n` is odd, and `n • x = 0` if `n` is even.
This is because `2 • x = x + x = 0` in any ring of characteristic 2. -/
instance : AddCommGroup ConcreteBF128Ghash where
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  nsmul := fun n x => if n % 2 = 0 then 0 else x
  zsmul := fun n x => if n % 2 = 0 then 0 else x
  nsmul_zero := fun x => by
    rfl
  nsmul_succ := nsmul_succ
  zsmul_zero' := fun x => by
    rfl
  zsmul_succ' := zsmul_succ
  zsmul_neg' := zsmul_neg

end AddCommGroupInstance

-- Natural number casting: even numbers → 0, odd numbers → 1
def natCast (n : ℕ) : ConcreteBF128Ghash := if n % 2 = 0 then 0 else 1

instance : NatCast ConcreteBF128Ghash where
  natCast := natCast

@[simp] lemma natCast_eq (n : ℕ) : (↑n : ConcreteBF128Ghash) = natCast n := rfl

lemma natCast_zero : natCast 0 = 0 := by simp [natCast]

lemma natCast_succ (n : ℕ) : natCast (n + 1) = natCast n + 1 := by
  simp [natCast]
  by_cases h : n % 2 = 0
  · -- If n is even, then n+1 is odd
    have h_succ : (n + 1) % 2 = 1 := by omega
    simp [h, h_succ]
  · -- If n is odd, then n+1 is even
    have h_succ : (n + 1) % 2 = 0 := by omega
    simp only [h, h_succ]; norm_num;
    rw [add_self_cancel]

-- Integer casting: same as natural casting (mod 2)
def intCast (n : ℤ) : ConcreteBF128Ghash := if n % 2 = 0 then 0 else 1

instance : IntCast ConcreteBF128Ghash where
  intCast := intCast

lemma intCast_ofNat (n : ℕ) : intCast (n : ℤ) = natCast n := by
  have h : ((n : ℤ) % 2 = 0) ↔ n % 2 = 0 := by omega
  simp only [intCast, natCast, h]

lemma intCast_negSucc (n : ℕ) : intCast (Int.negSucc n) = -(↑(n + 1) : ConcreteBF128Ghash) := by
  by_cases h_mod : (n + 1) % 2 = 0
  · have h_neg : ( - (n + 1 : ℤ)) % 2 = 0 := by omega
    unfold intCast
    have int_neg_succ : Int.negSucc n = - (n + 1 : ℤ) := by rfl
    rw [int_neg_succ, h_neg]
    have h_nat : (↑(n + 1) : ConcreteBF128Ghash) = (0 : ConcreteBF128Ghash) := by
      simp only [natCast_eq, natCast, h_mod]; rfl
    rw [h_nat]; rfl
  · have h_neg : ( - (n + 1 : ℤ)) % 2 = 1 := by omega
    unfold intCast
    have int_neg_succ : Int.negSucc n = - (n + 1 : ℤ) := by rfl
    rw [int_neg_succ, h_neg, ite_eq_right (by simp)]
    have h_nat : (↑(n + 1) : ConcreteBF128Ghash) = (1 : ConcreteBF128Ghash) := by
      simp only [natCast_eq, natCast, h_mod]; rfl
    rw [h_nat]; rfl

/-- Squaring in GF(2^128). -/
def square (a : ConcreteBF128Ghash) : ConcreteBF128Ghash := a * a

/-- Squaring on the two-limb kernel. Compiled code runs this in place of `square`. -/
def squareFast (a : ConcreteBF128Ghash) : ConcreteBF128Ghash :=
  ofFast (Fast.FastBF128Ghash.square (toFast a))

/-- The kernel squares as the specification does. -/
theorem ofFast_square (v : Fast.FastBF128Ghash) :
    ofFast (Fast.FastBF128Ghash.square v) = square (ofFast v) := by
  rw [Fast.FastBF128Ghash.square_eq_mul]
  exact ofFast_mul v v

@[csimp] theorem square_eq_squareFast : @square = @squareFast := by
  funext a
  rw [squareFast, ofFast_square, ofFast_toFast]

/-- Computes a^(2^k) by repeated squaring. -/
def powTwoPow (a : ConcreteBF128Ghash) (k : Nat) : ConcreteBF128Ghash :=
  match k with
  | 0 => a
  | n + 1 => powTwoPow (square a) n

/-- The kernel's repeated squaring agrees with the specification's. -/
theorem ofFast_powTwoPow (v : Fast.FastBF128Ghash) (k : Nat) :
    ofFast (Fast.FastBF128Ghash.powTwoPow v k) = powTwoPow (ofFast v) k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Fast.FastBF128Ghash.powTwoPow, powTwoPow, ih, ofFast_square]

/-- Repeated squaring on the two-limb kernel. Compiled code runs this in place of
`powTwoPow`. -/
def powTwoPowFast (a : ConcreteBF128Ghash) (k : Nat) : ConcreteBF128Ghash :=
  ofFast (Fast.FastBF128Ghash.powTwoPow (toFast a) k)

@[csimp] theorem powTwoPow_eq_powTwoPowFast : @powTwoPow = @powTwoPowFast := by
  funext a k
  rw [powTwoPowFast, ofFast_powTwoPow, ofFast_toFast]

/-- Invert using repeated squaring and a fixed addition chain for 127.
Zero maps to zero; a nonzero element `a` maps to `a^(2^128 - 2)`. -/
def invItohTsujii (a : ConcreteBF128Ghash) : ConcreteBF128Ghash :=
  if a.toBitVec.toNat = 0 then 0 else
    -- Addition chain for 127:
    -- 1 -> 2 -> 3 -> 6 -> 7 -> 14 -> 15 -> 30 -> 31 -> 62 -> 63 -> 126 -> 127
    let u1 := a                         -- 2^1 - 1
    let u2 := (powTwoPow u1 1) * u1        -- 2^2 - 1
    let u3 := (powTwoPow u2 1) * u1        -- 2^3 - 1
    let u6 := (powTwoPow u3 3) * u3        -- 2^6 - 1
    let u7 := (powTwoPow u6 1) * u1        -- 2^7 - 1
    let u14 := (powTwoPow u7 7) * u7       -- 2^14 - 1
    let u15 := (powTwoPow u14 1) * u1      -- 2^15 - 1
    let u30 := (powTwoPow u15 15) * u15    -- 2^30 - 1
    let u31 := (powTwoPow u30 1) * u1      -- 2^31 - 1
    let u62 := (powTwoPow u31 31) * u31    -- 2^62 - 1
    let u63 := (powTwoPow u62 1) * u1      -- 2^63 - 1
    let u126 := (powTwoPow u63 63) * u63   -- 2^126 - 1
    let u127 := (powTwoPow u126 1) * u1    -- 2^127 - 1
    square u127                         -- 2^128 - 2

/-- Inversion on the two-limb kernel. Compiled code runs this in place of `invItohTsujii`. -/
def invFast (a : ConcreteBF128Ghash) : ConcreteBF128Ghash :=
  ofFast (Fast.FastBF128Ghash.inv (toFast a))

/-- The kernel inverts as the specification does. -/
theorem ofFast_inv (v : Fast.FastBF128Ghash) :
    ofFast (Fast.FastBF128Ghash.inv v) = invItohTsujii (ofFast v) := by
  have hz : (v.lo == 0 && v.hi == 0) = decide ((ofFast v).toBitVec.toNat = 0) := by
    rw [toNat_ofFast, Fast.FastBF128Ghash.toNat]
    have h : v.lo.toNat + v.hi.toNat * 2 ^ 64 = 0 ↔ v.lo = 0 ∧ v.hi = 0 := by
      rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, UInt64.toNat_zero]
      omega
    simp only [h, Bool.decide_and]
    rfl
  have hmul (u w : Fast.FastBF128Ghash) :
      ofFast (Fast.FastBF128Ghash.mul u w) = ofFast u * ofFast w :=
    ofFast_mul u w
  rw [Fast.FastBF128Ghash.inv, invItohTsujii, hz]
  by_cases h : (ofFast v).toBitVec.toNat = 0
  · simp only [h, decide_true, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hmul, ofFast_powTwoPow,
      ofFast_square]

@[csimp] theorem invItohTsujii_eq_invFast : @invItohTsujii = @invFast := by
  funext a
  rw [invFast, ofFast_inv, ofFast_toFast]

instance : Inv ConcreteBF128Ghash where
  inv a := invItohTsujii a

lemma inv_zero : (0 : ConcreteBF128Ghash)⁻¹ = 0 := by
  simp [Inv.inv]
  unfold invItohTsujii
  simp

instance instDivConcreteBF128Ghash : Div (ConcreteBF128Ghash) where
  div a b := a * (Inv.inv b)

/-- Compatibility name for division inherited from the homogeneous division instance. -/
@[deprecated "Use the inferred homogeneous division instance." (since := "2026-09-16")]
abbrev instHDivConcreteBF128Ghash :
    HDiv ConcreteBF128Ghash ConcreteBF128Ghash ConcreteBF128Ghash := inferInstance

lemma div_eq_mul_inv (a b : ConcreteBF128Ghash) : a / b = a * b⁻¹ := by rfl

end BF128Ghash
