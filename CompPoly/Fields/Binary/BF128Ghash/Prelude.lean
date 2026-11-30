/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao, Dimitris Mitsios
-/
module

public import CompPoly.Fields.Binary.Common

/-! # BinaryField128Ghash Prelude

Define GF(2^128) as a single field extension over GF(2) using the GHASH polynomial
from AES-GCM: P(X) = X^128 + X^7 + X^2 + X + 1.

## Main Definitions

### Polynomial Definitions
- `ghashPoly`: The defining polynomial X^128 + X^7 + X^2 + X + 1 over GF(2)
- `ghashTail`: The tail polynomial X^7 + X^2 + X + 1

### Verification Functions
- `checkDivStep`: Verifies a division step
- `verify_div_step`: Correctness theorem for division step verification

For BitVec operations (`clMul`, `clSq`, `toPoly`) and shared lemmas, see
`ArkLib.Data.FieldTheory.BinaryField.Common`.
-/

@[expose] public section

namespace BF128Ghash

open Polynomial AdjoinRoot BinaryField

-- Re-export common definitions for convenience
export BinaryField (B128 B256 to256 to256_toNat clMul clSq toPoly clMul_unfold
  toPoly_one_eq_one toPoly_zero_eq_zero toPoly_ne_zero_iff_ne_zero
  toPoly_degree_lt_w toPoly_degree_of_lt_two_pow BitVec_lt_two_pow_of_toPoly_degree_lt
  toPoly_xor toPoly_fold_xor toPoly_128_extend_256 toPoly_shiftLeft_no_overflow
  toPoly_one_shiftLeft
  toPoly_clMul gcd_eq_gcd_next_step gcd_one_zero)

section GHASHPolynomial

/-- The GHASH polynomial: P(X) = X^128 + X^7 + X^2 + X + 1 over GF(2).
This is the irreducible polynomial used in AES-GCM. -/
noncomputable def ghashPoly : Polynomial (ZMod 2) :=
  X^128 + X^7 + X^2 + X + 1

/--
The tail of GHASH poly: T(X) = X^7 + X^2 + X + 1
-/
@[reducible]
noncomputable def ghashTail : Polynomial (ZMod 2) := X^7 + X^2 + X + 1

@[simp]
lemma ghashPoly_eq_X_pow_add_tail : ghashPoly = X^128 + ghashTail := by
  unfold ghashPoly ghashTail
  ring

@[simp]
lemma ghashTail_natDegree : ghashTail.natDegree = 7 := by
  unfold ghashTail
  rw [add_assoc, add_assoc]
  rw [natDegree_add_eq_left_of_natDegree_lt (h := by
    simp only [natDegree_pow, natDegree_X, mul_one];
    rw [natDegree_add_eq_left_of_natDegree_lt (h := by
      simp only [natDegree_pow, natDegree_X, mul_one]
      rw [natDegree_add_eq_left_of_natDegree_lt (h := by
        simp only [natDegree_one, natDegree_X, zero_lt_one] )]
      simp only [natDegree_X, Nat.one_lt_ofNat]
    )];
    simp only [natDegree_pow, natDegree_X, mul_one, Nat.reduceLT])]
  simp only [natDegree_pow, natDegree_X, mul_one]

/-- The degree of the GHASH polynomial is 128. -/
lemma ghashPoly_natDegree : (ghashPoly).natDegree = 128 := by
  unfold ghashPoly
  -- The polynomial is of the form A + B.
  -- If deg(B) < deg(A), then deg(A + B) = deg(A).
  rw [add_assoc, add_assoc, add_assoc]
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · -- Goal 1: Prove natDegree (X^128) = 128
    exact natDegree_X_pow 128
  · -- Goal 2: Prove natDegree (X^7 + X^2 + X + 1) < natDegree (X^128)
    rw [←add_assoc, ←add_assoc]
    simp only [ghashTail_natDegree, natDegree_pow, natDegree_X, mul_one, Nat.reduceLT]

/-- The GHASH polynomial is monic. -/
lemma ghashPoly_monic : Monic ghashPoly := by
  unfold Monic leadingCoeff
  -- Use our degree lemma to look at the right index
  rw [ghashPoly_natDegree]
  unfold ghashPoly
  -- coeff (A + B) i = coeff A i + coeff B i
  rw [coeff_add, coeff_add, coeff_add, coeff_add]
  -- coeff (X^n) n = 1
  rw [coeff_X_pow 128, ite_eq_left rfl]
  -- coeff (X^k) 128 = 0 for k < 128
  rw [coeff_X_pow 7, ite_eq_right (by norm_num)]
  rw [coeff_X_pow 2, ite_eq_right (by norm_num)]
  rw [coeff_X, ite_eq_right (by norm_num)]
  rw [coeff_one, ite_eq_right (by norm_num)]
  -- 1 + 0 + 0 + 0 + 0 = 1
  simp only [add_zero]

/-- The GHASH polynomial is nonzero. -/
lemma ghashPoly_ne_zero : ghashPoly ≠ 0 := ghashPoly_monic.ne_zero

lemma ghashPoly_degree : (ghashPoly).degree = 128 := by
  rw [degree_eq_natDegree (hp := by exact ghashPoly_ne_zero)]
  simp only [ghashPoly_natDegree, Nat.cast_ofNat]

end GHASHPolynomial

/-! ### Kernel-Efficient Checkers -/

section KernelEfficientCheckers

/-- Carry-less (polynomial) multiply using structural recursion on `n`,
    iterating over bits `0 .. n-1` of `a`.
    Uses only `Nat.testBit`, `Nat.xor`, `Nat.shiftLeft` —
    no `Finset.fold`, no `BitVec`, no `Nat.mod`. -/
def clMulNat (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let prev := clMulNat a b n
    if a.testBit n then prev ^^^ (b <<< n) else prev

/-- Kernel-efficient version of `checkDivStep`.
    Preserves the full `B256` semantics of the public checker, but computes via
    `Nat` structural recursion instead of the `BitVec` fold. -/
def checkDivStep (a q b r : B256) : Bool :=
  let rhs := clMulNat q.toNat b.toNat 256 ^^^ r.toNat
  a.toNat == rhs

/-- If `a < 2^m`, then iterating `clMulNat` beyond bit `m-1` is a no-op,
    because `a.testBit i = false` for all `i ≥ m`. -/
theorem clMulNat_high_bits_zero (a b m n : Nat) (hmn : m ≤ n) (ha : a < 2 ^ m) :
    clMulNat a b n = clMulNat a b m := by
  induction n with
  | zero => simp [show m = 0 by omega]
  | succ k ih =>
    by_cases hk : m ≤ k
    · have h_bit : a.testBit k = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le ha (pow_le_pow_right' (by omega : 1 ≤ 2) hk))
      have step : clMulNat a b (k + 1) = clMulNat a b k := by
        show (if a.testBit k then (clMulNat a b k) ^^^ (b <<< k)
              else clMulNat a b k) = clMulNat a b k
        simp [h_bit]
      rw [step]; exact ih (by omega)
    · simp [show m = k + 1 by omega]

/-- Reinterpret a 256-bit vector's `toNat` back as the original bitvector. -/
private theorem ofNat_toB256 (x : B256) : (BitVec.ofNat 256 x.toNat : B256) = x := by
  simp [BitVec.ofNat_toNat]

/-- `BitVec.ofNat 256` transports `Nat.xor` to `BitVec.xor`. -/
private theorem ofNat_xor_256 (x y : Nat) :
    (BitVec.ofNat 256 (x ^^^ y) : B256) =
      (BitVec.ofNat 256 x : B256) ^^^ (BitVec.ofNat 256 y : B256) := by
  apply BitVec.eq_of_toNat_eq
  change (x ^^^ y) % 2 ^ 256 =
    (((BitVec.ofNat 256 x : B256) ^^^ (BitVec.ofNat 256 y : B256)).toNat)
  rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.xor_mod_two_pow]

/-- `BitVec.ofNat 256` transports left shift modulo `2^256`. -/
private theorem ofNat_shiftLeft_256 (x n : Nat) :
    (BitVec.ofNat 256 (x <<< n) : B256) =
      ((BitVec.ofNat 256 x : B256) <<< n) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftLeft_eq, Nat.mod_mul_mod]

/-- Bitvector view of `clMulNat`: a `range`-fold using the same xor/shift pattern. -/
private theorem clMulNat_bv_eq_fold_range (a b : Nat) :
    ∀ n,
      (BitVec.ofNat 256 (clMulNat a b n) : B256) =
        (Finset.range n).fold BitVec.xor 0
          (fun i => if a.testBit i then ((BitVec.ofNat 256 b : B256) <<< i) else 0)
  | 0 => by simp [clMulNat]
  | n + 1 => by
      rw [Finset.range_add_one, Finset.fold_insert (by simp)]
      by_cases hbit : a.testBit n
      · simp [clMulNat, hbit, clMulNat_bv_eq_fold_range a b n,
          ofNat_shiftLeft_256, BitVec.xor_comm]
      · simp [clMulNat, hbit, clMulNat_bv_eq_fold_range a b n]

/-- Rewrite `clMul` from a fold over `Fin 128` to a fold over `range 128`. -/
private theorem clMul_eq_fold_range (a b : B128) :
    clMul a b =
      (Finset.range 128).fold BitVec.xor 0
        (fun i => if a.toNat.testBit i then (to256 b) <<< i else 0) := by
      rw [clMul_unfold, fold_range_xor_eq_foldl]
      rfl

/-- The 256-step Nat checker matches `clMul` on all `B256` inputs. -/
private theorem clMulNat_bv_eq_clMul (a b : B128) :
    (BitVec.ofNat 256 (clMulNat a.toNat b.toNat 128) : B256) = clMul a b := by
    rw [ clMulNat_bv_eq_fold_range, clMul_eq_fold_range]
    rw [← to256_toNat b, ofNat_toB256]

private theorem toNat_truncate_of_lt {n m : Nat} (v : BitVec n)
    (hv : v.toNat < 2^m) :
    (v.truncate m).toNat = v.toNat := by
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt hv

theorem to256_truncate_128 (v : B256) (hv : v.toNat < 2^128) :
    to256 (v.truncate 128) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [to256_toNat, toNat_truncate_of_lt v hv]

theorem toPoly_truncate_128 (v : B256) (hv : v.toNat < 2^128) :
    toPoly (v.truncate 128) = toPoly v := by
  rw [← toPoly_128_extend_256, to256_truncate_128 v hv]

theorem toPoly_clMul_B256 (q b : B256) (hq : q.toNat < 2^128) (hb : b.toNat < 2^128) :
    toPoly (clMul (q.truncate 128) (b.truncate 128)) = toPoly q * toPoly b := by
      rw [toPoly_clMul, toPoly_truncate_128 q hq, toPoly_truncate_128 b hb]

/-- Soundness of the kernel-efficient division-step checker. -/
theorem verify_div_step_bounded (a q b r : B256) (hq : q.toNat < 2 ^ 128)
    (hb : b.toNat < 2 ^ 128) :
    a.toNat = clMulNat q.toNat b.toNat 128 ^^^ r.toNat →
    toPoly a = (toPoly q) * (toPoly b) + (toPoly r) := by
  intro h
  have hBv : (BitVec.ofNat 256 a.toNat : B256) =
      (BitVec.ofNat 256 (clMulNat q.toNat b.toNat 128 ^^^ r.toNat) : B256) := by
    simpa using congrArg (fun n => (BitVec.ofNat 256 n : B256)) h
  rw [ofNat_toB256 a, ofNat_xor_256, ofNat_toB256 r] at hBv
  rw [← toNat_truncate_of_lt q hq, ← toNat_truncate_of_lt b hb,
      clMulNat_bv_eq_clMul (q.truncate 128) (b.truncate 128)] at hBv
  apply_fun toPoly at hBv
  rw [toPoly_xor, toPoly_clMul_B256 q b hq hb] at hBv
  exact hBv

/-- Soundness of the kernel-efficient division-step checker. -/
theorem verify_div_step (a q b r : B256) (hq : q.toNat < 2 ^ 128)
    (hb : b.toNat < 2 ^ 128) :
    checkDivStep a q b r = true →
    toPoly a = (toPoly q) * (toPoly b) + (toPoly r) := by
  intro h
  unfold checkDivStep at h
  rw [beq_iff_eq] at h
  have hBv : (BitVec.ofNat 256 a.toNat : B256) =
      (BitVec.ofNat 256 (clMulNat q.toNat b.toNat 256 ^^^ r.toNat) : B256) := by
    simpa using congrArg (fun n => (BitVec.ofNat 256 n : B256)) h
  rw [ofNat_toB256 a, ofNat_xor_256, ofNat_toB256 r] at hBv
  rw [clMulNat_high_bits_zero q.toNat b.toNat 128 256 (by omega) hq] at hBv
  rw [← toNat_truncate_of_lt q hq, ← toNat_truncate_of_lt b hb,
      clMulNat_bv_eq_clMul (q.truncate 128) (b.truncate 128)] at hBv
  apply_fun toPoly at hBv
  rw [toPoly_xor, toPoly_clMul_B256 q b hq hb] at hBv
  exact hBv

end KernelEfficientCheckers

end BF128Ghash
