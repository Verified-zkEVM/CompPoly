/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Ozdemir
-/
module

public import CompPoly.Data.Polynomial.Rabin
public import CompPoly.Data.Polynomial.RabinCertificateBinary
import Mathlib.Data.Nat.Bitwise
import Mathlib.RingTheory.AdjoinRoot

/-!
# Kernel-checked irreducibility of sparse polynomials over `𝔽₂`

`CompPoly.RabinCert.BinarySparse.check n es certs` is a Boolean that implies that the polynomial
`X ^ n + ∑ e ∈ es, X ^ e` over `ZMod 2` is irreducible
(`CompPoly.RabinCert.BinarySparse.irreducible_of_check`). The checker itself tests every parameter
condition.

The checker runs Rabin's test (`Polynomial.irreducible_of_rabin`). It checks that `X ^ (2 ^ n) = X`
modulo `f` by `n` squarings. For each prime `ℓ ∣ n`, it takes a cofactor `c` from `certs` and checks
that `c * (X ^ (2 ^ (n / ℓ)) + X) = 1` modulo `f`, which makes `f` coprime to
`X ^ (2 ^ (n / ℓ)) - X`. The checker also tests that every prime `ℓ ∣ n` has its cofactor in
`certs`. The cofactors are untrusted certificates, and
`scripts/gen_rabin_certificate_binary_sparse.py` computes them. `check` and the definitions that it
uses are `@[expose]`, so that the kernel can evaluate them from another module.

## Why the kernel checks it quickly

The checker reads a `ℕ` as a polynomial by its bits. Addition is `^^^`, a shift is `<<<`, and a
reduction modulo `f` is a few shifted additions. `forceNat` makes the kernel reduce a `ℕ` to a
literal before the next step uses it, so that the kernel does not evaluate a shared term again.
Squaring spreads the bits (`spreadBits`, ten shift-and-mask steps) and then reduces twice
(`reduceHigh`).

## Generality against cost

This file trades generality for cost. `CompPoly/Data/Polynomial/RabinCertificateBinary.lean`
checks a chain that stores a quotient and a remainder for every step, with a carry-less product
that accepts any modulus. This checker stores only the cofactors, and it accepts a modulus
`X ^ n + ∑ e ∈ es, X ^ e` only when `2 ≤ n ≤ 1024` and `e ≤ n / 2` for every `e ∈ es`. The bound
on `n` holds because `spreadBits` handles inputs below `2 ^ 1024`. The bound on `e` holds because
two reductions then bring a square fully below degree `n`. For any other modulus, use
`CompPoly/Data/Polynomial/RabinCertificateBinary.lean`. A modulus outside these limits makes
`check` return `false`, and no irreducibility proof follows. `check` can also return `false` for
an irreducible polynomial that meets the limits, if `certs` is wrong or incomplete.

The cofactor check uses the carry-less product `CompPoly.RabinCert.Binary.clmul`, and the proofs
read a bitmask as a polynomial with `CompPoly.RabinCert.Binary.toPoly`. Both come from
`CompPoly/Data/Polynomial/RabinCertificateBinary.lean`, together with their lemmas.

## Main definitions

* `modulus n es` — the polynomial `X ^ n + ∑ e ∈ es, X ^ e` over `ZMod 2`.
* `check n es certs` — the Boolean test.

## Main statements

* `irreducible_of_check` — `check n es certs = true` implies `Irreducible (modulus n es)`.
* `degree_modulus`, `natDegree_modulus`, `monic_modulus` — if every `e ∈ es` is below `n`, then
  `modulus n es` is monic of degree `n`.

## References

* [Rabin80] Michael O. Rabin, *Probabilistic Algorithms in Finite Fields*,
  SIAM Journal on Computing 9(2), 1980.
-/

open Polynomial

-- `2 ^ 2048` appears as a literal in the `spreadBits` masks and in their bounds.
set_option exponentiation.threshold 4096

namespace CompPoly.RabinCert.BinarySparse

public section

/-- The modulus `X ^ n + ∑ e ∈ es, X ^ e` over `𝔽₂`. -/
@[expose] noncomputable def modulus (n : ℕ) (es : List ℕ) : (ZMod 2)[X] :=
  X ^ n + (es.map (X ^ ·)).sum

/-! ### The checker -/

/-- Evaluate a natural number before passing it on. -/
@[expose] def forceNat {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- Spread the bits of `x`, inserting a zero after each bit. Valid for `x < 2 ^ 1024`. -/
@[expose] def spreadBits (x : ℕ) : ℕ :=
  [512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun x k => forceNat x fun x => (x ||| (x <<< k)) &&& ((2 ^ 2048 - 1) / (2 ^ k + 1))) x

/-- The bitmask with the bits `es` set. -/
private def bitMask : List ℕ → ℕ
  | [] => 0
  | e :: es => 2 ^ e ^^^ bitMask es

/-- `acc ⊕ ⨁_{e ∈ es} h <<< e`. -/
@[expose] def addShifts (h : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | e :: es, acc => forceNat (acc ^^^ (h <<< e)) (addShifts h es)

/-- One reduction step modulo `X ^ n + ∑ e ∈ es, X ^ e`: the high part `s >>> n` is added back
at the positions `es`. -/
@[expose] def reduceHigh (n : ℕ) (es : List ℕ) (s : ℕ) : ℕ :=
  forceNat s fun s => forceNat (s >>> n) fun h => addShifts h es (s % 2 ^ n)

/-- Squaring modulo `f`, for `x < 2 ^ n`. -/
@[expose] def sqMod (n : ℕ) (es : List ℕ) (x : ℕ) : ℕ :=
  reduceHigh n es (reduceHigh n es (spreadBits x))

/-- `k` squarings of `x` modulo `f`. -/
@[expose] def frobIter (n : ℕ) (es : List ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => forceNat (sqMod n es x) (frobIter n es k)

/-- Check that `c * (r + z) = 1` modulo `f`, where `z` is the class of `X`. -/
@[expose] def isInverse (n : ℕ) (es : List ℕ) (c r : ℕ) : Bool :=
  reduceHigh n es (reduceHigh n es (Binary.clmul c (r ^^^ 2))) == 1

/-- Check that every prime divisor `ℓ` of `n` has the cofactor for `n / ℓ` in `ms`. A number `ℓ`
with a divisor `d` where `2 ≤ d < ℓ` is not prime and is skipped. -/
@[expose] def coversPrimeFactors (n : ℕ) (ms : List ℕ) : Bool :=
  (List.range' 2 (n - 1)).all fun ℓ =>
    n % ℓ != 0 || (List.range' 2 (ℓ - 2)).any (fun d => ℓ % d == 0) || ms.contains (n / ℓ)

/-- The Boolean test of Rabin's criterion for `modulus n es`.

* `2 ≤ n ≤ 1024`, and `2 * e ≤ n` for every `e ∈ es`.
* `X ^ (2 ^ n) = X` modulo `modulus n es`.
* Each `(m, c) ∈ certs` has `c * (X ^ (2 ^ m) + X) = 1` modulo `modulus n es`.
* Each prime divisor `ℓ` of `n` has `n / ℓ` among the `m` of `certs`. -/
@[expose] def check (n : ℕ) (es : List ℕ) (certs : List (ℕ × ℕ)) : Bool :=
  decide (2 ≤ n ∧ n ≤ 1024) && es.all (fun e => decide (2 * e ≤ n)) &&
  (frobIter n es n 2 == 2) &&
  certs.all (fun (m, c) => forceNat (frobIter n es m 2) fun r => isInverse n es c r) &&
  coversPrimeFactors n (certs.map Prod.fst)

/-! ### Bits as polynomials -/

/-- A bitmask below `2 ^ k` denotes a polynomial of degree below `k`. -/
private lemma toPoly_degree_lt (k a : ℕ) (ha : a < 2 ^ k) : (Binary.toPoly a).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [Binary.coeff_toPoly,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hm))]
  simp

private lemma toPoly_shiftLeft (a m : ℕ) : Binary.toPoly (a <<< m) = X ^ m * Binary.toPoly a := by
  ext i
  rw [Binary.coeff_toPoly, coeff_X_pow_mul', Nat.testBit_shiftLeft]
  by_cases h : m ≤ i
  · simp [h, Binary.coeff_toPoly]
  · simp [h]

/-- `x = (x mod 2 ^ m) ⊕ ((x >>> m) <<< m)`. -/
private lemma split_bits (x m : ℕ) : x = (x % 2 ^ m) ^^^ ((x >>> m) <<< m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i < m
  · simp [h, show ¬ m ≤ i by omega]
  · simp [h, show m ≤ i by omega, show m + (i - m) = i by omega]

private lemma toPoly_split (x m : ℕ) :
    Binary.toPoly x = Binary.toPoly (x % 2 ^ m) + X ^ m * Binary.toPoly (x >>> m) := by
  conv_lhs => rw [split_bits x m]
  rw [Binary.toPoly_xor, toPoly_shiftLeft]

private lemma toPoly_bitMask (es : List ℕ) : Binary.toPoly (bitMask es) = (es.map (X ^ ·)).sum := by
  induction es with
  | nil => simp [bitMask, Binary.toPoly_zero]
  | cons e es ih => simp only [bitMask, Binary.toPoly_xor, Binary.toPoly_two_pow, ih, List.map_cons,
      List.sum_cons]

/-- The bits `es`, each below `n`, give a mask below `2 ^ n`. -/
private theorem bitMask_lt {n : ℕ} : ∀ {es : List ℕ}, (∀ e ∈ es, e < n) → bitMask es < 2 ^ n
  | [], _ => by simp [bitMask]
  | e :: es, h => by
    simp only [bitMask]
    exact Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide) (h e (by simp)))
      (bitMask_lt fun e' he' => h e' (by simp [he']))

/-! ### Degree of the modulus -/

private lemma modulus_eq (n : ℕ) (es : List ℕ) :
    modulus n es = X ^ n + Binary.toPoly (bitMask es) := by
  rw [toPoly_bitMask]; rfl

/-- `modulus n es` has degree `n` if every `e ∈ es` is below `n`. -/
theorem degree_modulus {n : ℕ} {es : List ℕ} (h : ∀ e ∈ es, e < n) :
    (modulus n es).degree = n := by
  rw [modulus_eq, degree_add_eq_left_of_degree_lt] <;>
    simp [toPoly_degree_lt n _ (bitMask_lt h)]

/-- `modulus n es` has `natDegree` equal to `n` if every `e ∈ es` is below `n`. -/
theorem natDegree_modulus {n : ℕ} {es : List ℕ} (h : ∀ e ∈ es, e < n) :
    (modulus n es).natDegree = n :=
  natDegree_eq_of_degree_eq_some (degree_modulus h)

/-- `modulus n es` is monic if every `e ∈ es` is below `n`. -/
theorem monic_modulus {n : ℕ} {es : List ℕ} (h : ∀ e ∈ es, e < n) : (modulus n es).Monic := by
  rw [modulus_eq]
  exact monic_X_pow_add (toPoly_degree_lt n _ (bitMask_lt h))

/-! ### The quotient ring -/

/-- `a ↦ [toPoly a]` in `𝔽₂[X] / (modulus n es)`. -/
private noncomputable def residue (n : ℕ) (es : List ℕ) (a : ℕ) : AdjoinRoot (modulus n es) :=
  AdjoinRoot.mk _ (Binary.toPoly a)

private lemma residue_two_pow (n : ℕ) (es : List ℕ) :
    residue n es (2 ^ n) = residue n es (bitMask es) := by
  unfold residue
  rw [Binary.toPoly_two_pow, AdjoinRoot.mk_eq_mk]
  have : (X : (ZMod 2)[X]) ^ n - Binary.toPoly (bitMask es) = modulus n es := by
    rw [modulus_eq, CharTwo.sub_eq_add]
  rw [this]

private lemma residue_two {n : ℕ} {es : List ℕ} : residue n es 2 = AdjoinRoot.mk _ X := by
  rw [residue, Binary.toPoly_two]

/-! ### The squaring step -/

private lemma forceNat_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- The mask bits below `2048`, as a Boolean check on one bit. -/
private def spreadMaskOk (k i : ℕ) : Bool :=
  ((2 ^ 2048 - 1) / (2 ^ k + 1)).testBit i == decide (i / k % 2 = 0)

/-- All mask bits below `2048` agree with the block-parity description. -/
private lemma spreadMask_below :
    [512, 256, 128, 64, 32, 16, 8, 4, 2, 1].all
      (fun k => (List.range 2048).all (spreadMaskOk k)) = true := by
  decide +kernel

/-- Bit `i` of the mask `(2 ^ 2048 - 1) / (2 ^ k + 1)`: set iff `i < 2048` and `i / k` is even. -/
private lemma spreadMask_testBit {k : ℕ} (hk : k ∈ [512, 256, 128, 64, 32, 16, 8, 4, 2, 1])
    (i : ℕ) :
    ((2 ^ 2048 - 1) / (2 ^ k + 1)).testBit i = decide (i < 2048 ∧ i / k % 2 = 0) := by
  by_cases hi : i < 2048
  · have h := spreadMask_below
    rw [List.all_eq_true] at h
    have h2 := h k hk
    rw [List.all_eq_true] at h2
    have h3 := h2 i (List.mem_range.2 hi)
    simp only [spreadMaskOk, beq_iff_eq] at h3
    rw [h3]
    simp [hi]
  · have hlt : (2 ^ 2048 - 1) / (2 ^ k + 1) < 2 ^ i := by
      refine lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (b := 2 ^ 2048) ?_ ?_)
      · exact Nat.sub_lt (by positivity) (by norm_num)
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow hlt]
    simp [hi]

/-- Invariant of the `spreadBits` loop after the step with shift `k`. -/
private def Spread (k x y : ℕ) : Prop :=
  ∀ i, y.testBit i = (decide (i < 2048 ∧ i / k % 2 = 0) && x.testBit (i / (2 * k) * k + i % k))

/-- The bit identity behind one `spreadBits` step, for block size `2 * k`. -/
private def Core (k : ℕ) : Prop := ∀ x i : ℕ,
    (decide (i < 2048 ∧ i / k % 2 = 0) &&
      ((decide (i < 2048 ∧ i / (2 * k) % 2 = 0) &&
          x.testBit (i / (2 * (2 * k)) * (2 * k) + i % (2 * k))) ||
        (decide (i ≥ k) && (decide (i - k < 2048 ∧ (i - k) / (2 * k) % 2 = 0) &&
          x.testBit ((i - k) / (2 * (2 * k)) * (2 * k) + (i - k) % (2 * k)))))) =
      (decide (i < 2048 ∧ i / k % 2 = 0) && x.testBit (i / (2 * k) * k + i % k))

/-- Block decomposition of `n` at block size `2 * k`, in terms of `n / k` and `n % k`. -/
private lemma blk {k : ℕ} (x n : ℕ) :
    (decide (n < 2048 ∧ n / (2 * k) % 2 = 0) &&
        x.testBit (n / (2 * (2 * k)) * (2 * k) + n % (2 * k))) =
      (decide (n < 2048 ∧ n / k / 2 % 2 = 0) &&
        x.testBit ((n / k / 4 * 2 + n / k % 2) * k + n % k)) := by
  have e1 : n / (2 * k) = n / k / 2 := by rw [mul_comm, Nat.div_div_eq_div_mul]
  have e2 : n / (2 * (2 * k)) = n / k / 4 := by
    rw [show 2 * (2 * k) = k * 4 by ring, ← Nat.div_div_eq_div_mul]
  have e3 : n % (2 * k) = n / k % 2 * k + n % k := by
    rw [mul_comm 2 k, Nat.mod_mul]; ring
  rw [e1, e2, e3,
    show n / k / 4 * (2 * k) + (n / k % 2 * k + n % k) = (n / k / 4 * 2 + n / k % 2) * k + n % k
      by ring]

private lemma core {k : ℕ} (hk : 0 < k) : Core k := by
  intro x i
  have e1 : i / (2 * k) = i / k / 2 := by rw [mul_comm, Nat.div_div_eq_div_mul]
  rw [blk x i, blk x (i - k), e1]
  rcases lt_or_ge i k with h | h
  · have hj : i / k = 0 := Nat.div_eq_of_lt h
    simp [hj, not_le.2 h]
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + k := ⟨i - k, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_div_right _ hk, Nat.add_mod_right]
    generalize i / k = J
    generalize i % k = R
    by_cases h1 : i + k < 2048 ∧ (J + 1) % 2 = 0
    · by_cases h2 : (J + 1) / 2 % 2 = 0
      · have e : (J + 1) / 4 * 2 + (J + 1) % 2 = (J + 1) / 2 := by omega
        have h3 : ¬(J / 2 % 2 = 0) := by omega
        rw [e]
        simp [h1, h2, h3]
      · have e : J / 4 * 2 + J % 2 = (J + 1) / 2 := by omega
        have h3 : J / 2 % 2 = 0 := by omega
        simp [h1, h2, h3, show i < 2048 by omega]
        rw [e]
    · simp [h1]

/-- One step of the `spreadBits` loop, from block size `2 * k` to `k`. -/
private lemma spread_step {k : ℕ} (hk : k ∈ [512, 256, 128, 64, 32, 16, 8, 4, 2, 1])
    {k2 x y : ℕ} (h2 : k2 = 2 * k) (hy : Spread k2 x y) :
    Spread k x ((y ||| (y <<< k)) &&& ((2 ^ 2048 - 1) / (2 ^ k + 1))) := by
  subst h2
  intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, spreadMask_testBit hk, hy i,
    hy (i - k)]
  have hpos : 0 < k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  exact (Bool.and_comm _ _).trans (core hpos x i)

/-- Bits of `x` at or above `1024` vanish. -/
private lemma testBit_eq_false {x : ℕ} (hx : x < 2 ^ 1024) {i : ℕ} (hi : 1024 ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))

/-- The invariant at the start of the loop. -/
private lemma spread_base {x : ℕ} (hx : x < 2 ^ 1024) : Spread 1024 x x := by
  intro i
  by_cases hi : i < 1024
  · have h : i / (2 * 1024) * 1024 + i % 1024 = i := by omega
    have h2 : i < 2048 ∧ i / 1024 % 2 = 0 := by omega
    simp [h, h2]
  · have h2 : ¬(i < 2048 ∧ i / 1024 % 2 = 0) := by omega
    simp [h2, testBit_eq_false hx (by omega : 1024 ≤ i)]

private theorem testBit_spreadBits {x : ℕ} (hx : x < 2 ^ 1024) (i : ℕ) :
    (spreadBits x).testBit i = (decide (i < 2048 ∧ i % 2 = 0) && x.testBit (i / 2)) := by
  have h1024 := spread_base hx
  have h512 := spread_step (k := 512) (by simp) (by norm_num : 1024 = 2 * 512) h1024
  have h256 := spread_step (k := 256) (by simp) (by norm_num : 512 = 2 * 256) h512
  have h128 := spread_step (k := 128) (by simp) (by norm_num : 256 = 2 * 128) h256
  have h64 := spread_step (k := 64) (by simp) (by norm_num : 128 = 2 * 64) h128
  have h32 := spread_step (k := 32) (by simp) (by norm_num : 64 = 2 * 32) h64
  have h16 := spread_step (k := 16) (by simp) (by norm_num : 32 = 2 * 16) h32
  have h8 := spread_step (k := 8) (by simp) (by norm_num : 16 = 2 * 8) h16
  have h4 := spread_step (k := 4) (by simp) (by norm_num : 8 = 2 * 4) h8
  have h2 := spread_step (k := 2) (by simp) (by norm_num : 4 = 2 * 2) h4
  have h1 := spread_step (k := 1) (by simp) (by norm_num : 2 = 2 * 1) h2
  have h := h1 i
  clear h1024 h512 h256 h128 h64 h32 h16 h8 h4 h2 h1
  simp only [spreadBits, List.foldl_cons, List.foldl_nil, forceNat_eq]
  rw [h]
  simp only [Nat.div_one, Nat.mul_one, Nat.mod_one, Nat.add_zero, Bool.decide_and]

private theorem toPoly_spreadBits {x : ℕ} (hx : x < 2 ^ 1024) :
    Binary.toPoly (spreadBits x) = Binary.toPoly x ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← ZMod.expand_card]
  ext i
  rw [coeff_expand (by norm_num)]
  simp only [Binary.coeff_toPoly, testBit_spreadBits hx]
  by_cases h2 : 2 ∣ i
  · obtain ⟨j, rfl⟩ := h2
    have e : 2 * j / 2 = j := by omega
    rcases lt_or_ge j 1024 with hj | hj
    · have h : 2 * j < 2048 := by omega
      simp [e, h]
    · simp [testBit_eq_false hx hj, e]
  · have : decide (i < 2048 ∧ i % 2 = 0) = false := by simp; omega
    simp [h2, this]

/-- Spreading an `n`-bit value gives a `2 n`-bit value. -/
private theorem spreadBits_lt {n x : ℕ} (hn : n ≤ 1024) (hx : x < 2 ^ n) :
    spreadBits x < 2 ^ (n + n) := by
  have hx' : x < 2 ^ 1024 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hn)
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_spreadBits hx' i]
  have : x.testBit (i / 2) = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
  simp [this]

/-! ### Reduction -/

private theorem toPoly_addShifts (h : ℕ) (es : List ℕ) (acc : ℕ) :
    Binary.toPoly (addShifts h es acc) =
      Binary.toPoly acc + Binary.toPoly (bitMask es) * Binary.toPoly h := by
  induction es generalizing acc with
  | nil => simp [addShifts, bitMask, Binary.toPoly_zero]
  | cons e es ih =>
    simp only [addShifts, forceNat_eq, bitMask]
    rw [ih, Binary.toPoly_xor, Binary.toPoly_xor, toPoly_shiftLeft, Binary.toPoly_two_pow]
    ring

private theorem residue_reduceHigh (n : ℕ) (es : List ℕ) (s : ℕ) :
    residue n es (reduceHigh n es s) = residue n es s := by
  have hX : (AdjoinRoot.mk (modulus n es) X) ^ n =
      AdjoinRoot.mk _ (Binary.toPoly (bitMask es)) := by
    have h := residue_two_pow n es
    unfold residue at h
    rwa [Binary.toPoly_two_pow, map_pow] at h
  simp only [reduceHigh, forceNat_eq]
  unfold residue
  rw [toPoly_addShifts, toPoly_split s n]
  simp only [map_add, map_mul, map_pow]
  rw [hX]

private theorem addShifts_lt {h B : ℕ} :
    ∀ {es : List ℕ} {acc : ℕ}, acc < 2 ^ B → (∀ e ∈ es, h <<< e < 2 ^ B) →
      addShifts h es acc < 2 ^ B
  | [], _, ha, _ => by simpa [addShifts] using ha
  | e :: es, _, ha, hs => by
    simp only [addShifts, forceNat_eq]
    exact addShifts_lt (Nat.xor_lt_two_pow ha (hs e (by simp)))
      (fun e' he' => hs e' (by simp [he']))

/-- `reduceHigh` keeps a value below `2 ^ B` if the input is below `2 ^ (n + m)`, the terms are at
most `d`, and `m + d ≤ B`. -/
private theorem reduceHigh_lt {n d m B s : ℕ} {es : List ℕ} (hes : ∀ e ∈ es, e ≤ d)
    (hs : s < 2 ^ (n + m)) (hm : m + d ≤ B) (hB : n ≤ B) : reduceHigh n es s < 2 ^ B := by
  simp only [reduceHigh, forceNat_eq]
  have hh : s >>> n < 2 ^ m := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, add_comm m]
    exact hs
  apply addShifts_lt
  · exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hB)
  · intro e he
    rw [Nat.shiftLeft_eq]
    calc s >>> n * 2 ^ e < 2 ^ m * 2 ^ e := Nat.mul_lt_mul_of_pos_right hh (by positivity)
      _ = 2 ^ (m + e) := (pow_add _ _ _).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by have := hes e he; omega)

private theorem sqMod_lt {n : ℕ} {es : List ℕ} (hn : n ≤ 1024) (hes : ∀ e ∈ es, e ≤ n / 2)
    {x : ℕ} (hx : x < 2 ^ n) : sqMod n es x < 2 ^ n := by
  unfold sqMod
  exact reduceHigh_lt (m := n / 2) hes
    (reduceHigh_lt (m := n) (B := n + n / 2) hes (spreadBits_lt hn hx) le_rfl (by omega))
    (by omega) le_rfl

private theorem residue_sqMod {n : ℕ} {es : List ℕ} (hn : n ≤ 1024) {x : ℕ} (hx : x < 2 ^ n) :
    residue n es (sqMod n es x) = residue n es x ^ 2 := by
  have hx' : x < 2 ^ 1024 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hn)
  unfold sqMod
  rw [residue_reduceHigh, residue_reduceHigh]
  unfold residue
  rw [toPoly_spreadBits hx', map_pow]

private theorem residue_frobIter {n : ℕ} {es : List ℕ} (hn : n ≤ 1024)
    (hes : ∀ e ∈ es, e ≤ n / 2) (k : ℕ) {x : ℕ} (hx : x < 2 ^ n) :
    frobIter n es k x < 2 ^ n ∧
      residue n es (frobIter n es k x) = residue n es x ^ 2 ^ k := by
  induction k generalizing x with
  | zero => simpa [frobIter] using hx
  | succ k ih =>
    simp only [frobIter, forceNat_eq]
    obtain ⟨h1, h2⟩ := ih (sqMod_lt hn hes hx)
    refine ⟨h1, ?_⟩
    rw [h2, residue_sqMod hn hx, ← pow_mul, pow_succ' 2 k]

/-! ### Multiplication and coprimality -/

/-- A cofactor `c` for `z ^ (2 ^ m) + z`, checked by `isInverse`, gives coprimality. -/
private theorem coprime_of_isInverse {n m c : ℕ} {es : List ℕ} (h2 : 2 < 2 ^ n) (hn : n ≤ 1024)
    (hes : ∀ e ∈ es, e ≤ n / 2) (h : isInverse n es c (frobIter n es m 2) = true) :
    IsCoprime (modulus n es) (X ^ (2 ^ m) - X) := by
  obtain ⟨hlt, hiter⟩ := residue_frobIter hn hes m h2
  unfold isInverse at h
  simp only [beq_iff_eq] at h
  have h1 := congrArg (residue n es) h
  rw [residue_reduceHigh, residue_reduceHigh] at h1
  unfold residue at h1 hiter
  rw [Binary.toPoly_clmul, Binary.toPoly_xor, Binary.toPoly_one,
    Binary.toPoly_two, map_one, map_mul, map_add, hiter, Binary.toPoly_two] at h1
  rw [CharTwo.sub_eq_add]
  have h' : AdjoinRoot.mk (modulus n es) ((X ^ (2 ^ m) + X) * Binary.toPoly c) =
      AdjoinRoot.mk (modulus n es) 1 := by
    rw [map_mul, map_add, map_pow, map_one, mul_comm]
    exact h1
  rw [AdjoinRoot.mk_eq_mk] at h'
  obtain ⟨d, hd⟩ := h'
  exact ⟨-d, Binary.toPoly c, by linear_combination hd⟩

/-! ### Primes and soundness -/

/-- A prime `ℓ` has no divisor `d` with `2 ≤ d < ℓ`. -/
private lemma not_any_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (List.range' 2 (ℓ - 2)).any (fun d => ℓ % d == 0) = false := by
  rw [Bool.eq_false_iff, Ne, List.any_eq_true]
  rintro ⟨d, hd, hdℓ⟩
  rw [List.mem_range'_1] at hd
  rw [beq_iff_eq] at hdℓ
  rcases hℓ.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdℓ) with h | h <;> omega

/-- Soundness of `coversPrimeFactors`. -/
private lemma mem_of_coversPrimeFactors {n : ℕ} {ms : List ℕ} (h : coversPrimeFactors n ms = true)
    {ℓ : ℕ} (hℓ : ℓ ∈ n.primeFactors) : n / ℓ ∈ ms := by
  obtain ⟨hp, hdvd, hn⟩ := Nat.mem_primeFactors.1 hℓ
  rw [coversPrimeFactors, List.all_eq_true] at h
  have hle : ℓ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
  have := h ℓ (List.mem_range'_1.2 ⟨hp.two_le, by have := hp.two_le; omega⟩)
  rw [not_any_of_prime hp, Nat.mod_eq_zero_of_dvd hdvd] at this
  simpa using this

/-- **Soundness of `check`.** If `check n es certs` holds, then `X ^ n + ∑ e ∈ es, X ^ e` is
irreducible over `𝔽₂`. -/
theorem irreducible_of_check {n : ℕ} {es : List ℕ} {certs : List (ℕ × ℕ)}
    (h : check n es certs = true) : Irreducible (modulus n es) := by
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hn2, hn⟩, hes'⟩, hfrob⟩, hcert⟩, hcover⟩ := h
  have hlt2 : ∀ e ∈ es, e < n := fun e he => by have := hes' e he; omega
  have hes : ∀ e ∈ es, e ≤ n / 2 := fun e he => by have := hes' e he; omega
  have h2 : 2 < 2 ^ n :=
    lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn2)
  have hdvd : modulus n es ∣ X ^ (2 ^ n) - X := by
    have ht := (residue_frobIter hn hes n h2).2
    rw [hfrob, residue_two] at ht
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← ht, sub_self]
  refine Polynomial.irreducible_of_rabin (ZMod.card 2) (natDegree_modulus hlt2) (by omega) hdvd ?_
  intro p hp
  obtain ⟨⟨m, c⟩, hmem, hmeq⟩ := List.mem_map.1 (mem_of_coversPrimeFactors hcover hp)
  have hc := hcert _ hmem
  simp only [forceNat_eq] at hc hmeq
  rw [← hmeq]
  exact coprime_of_isInverse h2 hn hes hc

end

end CompPoly.RabinCert.BinarySparse
