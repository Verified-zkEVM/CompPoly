/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Georgios Raikos, Gregor Mitscha-Baude
-/
module

public import CompPoly.Fields.Montgomery.Native64x4
public import Mathlib.Tactic.Linarith

/-!
# Correctness of four-limb CIOS Montgomery multiplication

A round accumulates `a * bi` exactly (`mulAccum_spec`) and cancels the low limb against a
multiple of the modulus (`mulReduce_spec`); folding four rounds gives
`2 ^ 256 * ⟦t₄⟧ = ⟦a⟧ * ⟦b⟧ + M * q`, the Montgomery product up to the final conditional
subtraction.

## Main results

* `mulRound_spec` — the round invariant with the `2 * q` bound
* `mul_spec` — `mul` is canonical and satisfies `2 ^ 256 * ⟦mul a b⟧ ≡ ⟦a⟧ * ⟦b⟧ [MOD q]`
-/

@[expose] public section

namespace Montgomery
namespace Native64x4

/-! ### Arithmetic helpers -/

/-- Scalar multiplication distributes over a limb recomposition. -/
theorem sum4_mul (a0 a1 a2 a3 b : ℕ) :
    (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 + 2 ^ 192 * a3) * b =
      a0 * b + 2 ^ 64 * (a1 * b) + 2 ^ 128 * (a2 * b) + 2 ^ 192 * (a3 * b) := by
  ring

/-- Scalar multiplication distributes over a limb recomposition, from the left. -/
theorem mul_sum4 (b a0 a1 a2 a3 : ℕ) :
    b * (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 + 2 ^ 192 * a3) =
      b * a0 + 2 ^ 64 * (b * a1) + 2 ^ 128 * (b * a2) + 2 ^ 192 * (b * a3) := by
  ring

/-- The Montgomery multiplier makes the low limb of the reduction vanish. -/
private theorem montM_low_zero {s negInv Q q0 w u : ℕ} (hs : s < 2 ^ 64)
    (hq0 : Q % 2 ^ 64 = q0) (hnq : negInv * Q % 2 ^ 64 = 2 ^ 64 - 1)
    (h : w + 2 ^ 64 * u = s + s * negInv % 2 ^ 64 * q0) (hw : w < 2 ^ 64) : w = 0 := by
  have hdvd : 2 ^ 64 ∣ s + s % 2 ^ 64 * negInv % 2 ^ 64 * Q :=
    Montgomery.dvd_add (2 ^ 64) Q negInv (by norm_num) hnq s
  rw [Nat.mod_eq_of_lt hs] at hdvd
  have hq0' : q0 % 2 ^ 64 = Q % 2 ^ 64 := by omega
  have hcong : (s + s * negInv % 2 ^ 64 * q0) % 2 ^ 64
      = (s + s * negInv % 2 ^ 64 * Q) % 2 ^ 64 :=
    Nat.ModEq.add_left s (Nat.ModEq.mul_left _ hq0')
  obtain ⟨c, hc⟩ := hdvd
  omega

/-- The accumulator stays below `2 * q` from one round to the next. -/
private theorem round_bound {T A bi m Q Tp : ℕ} (h : 2 ^ 64 * Tp = T + A * bi + m * Q)
    (hT : T < 2 * Q) (hA : A < Q) (hbi : bi < 2 ^ 64) (hm : m < 2 ^ 64) : Tp < 2 * Q := by
  nlinarith [h, hT, hA, hbi, hm]

/-! ### The accumulator -/

theorem State5.zero_toNat : State5.zero.toNat = 0 := by
  simp only [State5.toNat, State5.toLimbs4, State5.zero, Limbs4.toNat, UInt64.toNat_zero]

/-- The value of an accumulator in terms of its limbs. -/
theorem State5.toNat_eq (t : State5) :
    t.toNat = t.t0.toNat + 2 ^ 64 * t.t1.toNat + 2 ^ 128 * t.t2.toNat + 2 ^ 192 * t.t3.toNat +
      2 ^ 256 * t.t4.toNat := by
  simp only [State5.toNat, State5.toLimbs4, Limbs4.toNat]

/-! ### The accumulation step -/

/-- `mulAccum` adds `a * bi` to the accumulator exactly, with a one-bit carry limb. -/
theorem mulAccum_spec (a : Limbs4) (bi : UInt64) (t : State5) :
    (mulAccum a bi t).t5.toNat ≤ 1 ∧
      (mulAccum a bi t).toNat = t.toNat + a.toNat * bi.toNat := by
  obtain ⟨s0, k0, e0, h0⟩ := mac_spec t.t0 a.l0 bi 0
  obtain ⟨s1, k1, e1, h1⟩ := mac_spec t.t1 a.l1 bi k0
  obtain ⟨s2, k2, e2, h2⟩ := mac_spec t.t2 a.l2 bi k1
  obtain ⟨s3, k3, e3, h3⟩ := mac_spec t.t3 a.l3 bi k2
  obtain ⟨s4, s5, e4, h4, g4⟩ := adc_spec t.t4 k3 0 (by decide)
  rw [UInt64.toNat_zero] at h0 h4
  have hchain := carry_chain_sum h0 h1 h2 h3
  rw [← sum4_mul, ← Limbs4.toNat, Nat.add_zero] at hchain
  simp only [mulAccum, e0, e1, e2, e3, e4]
  refine ⟨g4, ?_⟩
  rw [State5.toNat_eq]
  simp only [State6.toNat, Limbs4.toNat] at hchain ⊢
  omega

/-! ### The reduction step -/

/-- `mulReduce` adds the multiple of the modulus that cancels the low limb, so dropping that
limb divides by `2 ^ 64` exactly. -/
theorem mulReduce_spec (q : Limbs4) (negInv : UInt64) (s : State6) (hs5 : s.t5.toNat ≤ 1)
    (hnq : negInv.toNat * q.toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    2 ^ 64 * (mulReduce q negInv s).toNat =
      s.toNat + (montM s.t0 negInv).toNat * q.toNat := by
  have hmv : (montM s.t0 negInv).toNat = s.t0.toNat * negInv.toNat % 2 ^ 64 :=
    montM_toNat _ _
  obtain ⟨w0, u0, f0, g0⟩ := mac_spec s.t0 (montM s.t0 negInv) q.l0 0
  obtain ⟨w1, u1, f1, g1⟩ := mac_spec s.t1 (montM s.t0 negInv) q.l1 u0
  obtain ⟨w2, u2, f2, g2⟩ := mac_spec s.t2 (montM s.t0 negInv) q.l2 u1
  obtain ⟨w3, u3, f3, g3⟩ := mac_spec s.t3 (montM s.t0 negInv) q.l3 u2
  obtain ⟨w4, u4, f4, g4, k4⟩ := adc_spec s.t4 u3 0 (by decide)
  rw [UInt64.toNat_zero] at g0 g4
  have hw0 : w0.toNat = 0 := by
    have hw := UInt64.toNat_lt w0
    rw [hmv] at g0
    exact montM_low_zero (UInt64.toNat_lt s.t0) (Limbs4.toNat_mod q) hnq
      (by rw [Nat.add_zero] at g0; exact g0) hw
  have hchain := carry_chain_sum g0 g1 g2 g3
  rw [← mul_sum4, ← Limbs4.toNat, Nat.add_zero] at hchain
  have hhead : (s.t5 + u4).toNat = s.t5.toNat + u4.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  simp only [mulReduce, f0, f1, f2, f3, f4]
  rw [State5.toNat_eq]
  simp only [State6.toNat, hhead]
  omega

/-! ### The round invariant -/

/-- The CIOS round invariant: one round accumulates `a * bi` and cancels the low limb against
a multiple `m` of the modulus; the accumulator stays below `2 * q`. -/
theorem mulRound_spec (q a : Limbs4) (negInv bi : UInt64) (t : State5)
    (hnq : negInv.toNat * q.toNat % 2 ^ 64 = 2 ^ 64 - 1)
    (haq : a.toNat < q.toNat) (htq : t.toNat < 2 * q.toNat) :
    (mulRound q negInv a bi t).toNat < 2 * q.toNat ∧
      ∃ m : ℕ, m < 2 ^ 64 ∧
        2 ^ 64 * (mulRound q negInv a bi t).toNat =
          t.toNat + a.toNat * bi.toNat + m * q.toNat := by
  obtain ⟨ha5, hav⟩ := mulAccum_spec a bi t
  have hrv := mulReduce_spec q negInv (mulAccum a bi t) ha5 hnq
  rw [hav] at hrv
  have hinv : 2 ^ 64 * (mulRound q negInv a bi t).toNat =
      t.toNat + a.toNat * bi.toNat + (montM (mulAccum a bi t).t0 negInv).toNat * q.toNat := by
    rw [mulRound]
    exact hrv
  exact ⟨round_bound hinv htq haq (UInt64.toNat_lt bi) (UInt64.toNat_lt _), _,
    UInt64.toNat_lt _, hinv⟩

/-! ### The four-round fold -/

/-- Folding the four round invariants into a single Montgomery identity. -/
private theorem fold4 {T1 T2 T3 T4 A Q B0 B1 B2 B3 m0 m1 m2 m3 : ℕ}
    (h0 : 2 ^ 64 * T1 = 0 + A * B0 + m0 * Q)
    (h1 : 2 ^ 64 * T2 = T1 + A * B1 + m1 * Q)
    (h2 : 2 ^ 64 * T3 = T2 + A * B2 + m2 * Q)
    (h3 : 2 ^ 64 * T4 = T3 + A * B3 + m3 * Q) :
    2 ^ 256 * T4 =
      (A * B0 + 2 ^ 64 * (A * B1) + 2 ^ 128 * (A * B2) + 2 ^ 192 * (A * B3)) +
      (m0 * Q + 2 ^ 64 * (m1 * Q) + 2 ^ 128 * (m2 * Q) + 2 ^ 192 * (m3 * Q)) := by
  omega

/-- The unnormalized product is below `2 * q` and agrees with Montgomery multiplication.
Only the first operand must be canonical; the second may be any four-limb value. -/
theorem mulUnreduced_spec (q : Limbs4) (negInv : UInt64) (a b : Limbs4)
    (hnq : negInv.toNat * q.toNat % 2 ^ 64 = 2 ^ 64 - 1) (haq : a.toNat < q.toNat) :
    (mulUnreduced q negInv a b).toNat < 2 * q.toNat ∧
      2 ^ 256 * (mulUnreduced q negInv a b).toNat ≡ a.toNat * b.toNat [MOD q.toNat] := by
  obtain ⟨L1, m0, hm0, r0⟩ :=
    mulRound_spec q a negInv b.l0 State5.zero hnq haq (by rw [State5.zero_toNat]; omega)
  obtain ⟨L2, m1, hm1, r1⟩ := mulRound_spec q a negInv b.l1 _ hnq haq L1
  obtain ⟨L3, m2, hm2, r2⟩ := mulRound_spec q a negInv b.l2 _ hnq haq L2
  obtain ⟨L4, m3, hm3, r3⟩ := mulRound_spec q a negInv b.l3 _ hnq haq L3
  rw [State5.zero_toNat] at r0
  have hfold := fold4 r0 r1 r2 r3
  rw [← mul_sum4, ← sum4_mul, ← Limbs4.toNat] at hfold
  refine ⟨L4, ?_⟩
  change (2 ^ 256 * (mulUnreduced q negInv a b).toNat) % q.toNat = _
  simp only [mulUnreduced]
  rw [hfold, Nat.add_mul_mod_self_right]

/-- The final conditional subtraction preserves the unnormalized product's congruence. -/
private theorem mul_finish (q : Limbs4) (t : State5) {A : ℕ}
    (hlt : t.toNat < 2 * q.toNat) (hmod : 2 ^ 256 * t.toNat ≡ A [MOD q.toNat]) :
    (condSubWide q t).toNat < q.toNat ∧
      2 ^ 256 * (condSubWide q t).toNat ≡ A [MOD q.toNat] := by
  refine ⟨condSubWide_lt q _ hlt, ?_⟩
  rw [condSubWide_toNat q _ hlt]
  split
  · exact hmod
  · refine (Nat.ModEq.mul_left _ ?_).trans hmod
    exact (Nat.modEq_iff_dvd' (by omega)).2 ⟨1, by omega⟩

/-- Montgomery multiplication is canonical and computes `a * b * (2 ^ 256)⁻¹ mod q`. -/
theorem mul_spec (q : Limbs4) (negInv : UInt64) (a b : Limbs4)
    (hnq : negInv.toNat * q.toNat % 2 ^ 64 = 2 ^ 64 - 1) (haq : a.toNat < q.toNat) :
    (mul q negInv a b).toNat < q.toNat ∧
      2 ^ 256 * (mul q negInv a b).toNat ≡ a.toNat * b.toNat [MOD q.toNat] := by
  obtain ⟨hbound, hmod⟩ := mulUnreduced_spec q negInv a b hnq haq
  exact mul_finish q _ hbound hmod

private theorem mulHi_comm (a b : UInt64) : mulHi a b = mulHi b a := by
  have h1 := mulHi_spec a b
  have h2 := mulHi_spec b a
  rw [UInt64.mul_comm b a, Nat.mul_comm b.toNat a.toNat] at h2
  apply UInt64.toNat_inj.mp
  omega

private theorem macWords_mul (t a b c : UInt64) :
    macWords t (a * b) (mulHi a b) c = mac t a b c := rfl

private theorem mac_comm (t a b c : UInt64) : mac t a b c = mac t b a c := by
  simp only [mac, UInt64.mul_comm a b, mulHi_comm a b]

/-- Sharing symmetric products preserves the CIOS square exactly. -/
theorem squareCached_eq_mul (q : Limbs4) (negInv : UInt64) (a : Limbs4) :
    squareCached q negInv a = mul q negInv a a := by
  have h01 : ∀ t c, mac t a.l1 a.l0 c = mac t a.l0 a.l1 c :=
    fun t c ↦ mac_comm t a.l1 a.l0 c
  have h02 : ∀ t c, mac t a.l2 a.l0 c = mac t a.l0 a.l2 c :=
    fun t c ↦ mac_comm t a.l2 a.l0 c
  have h03 : ∀ t c, mac t a.l3 a.l0 c = mac t a.l0 a.l3 c :=
    fun t c ↦ mac_comm t a.l3 a.l0 c
  have h12 : ∀ t c, mac t a.l2 a.l1 c = mac t a.l1 a.l2 c :=
    fun t c ↦ mac_comm t a.l2 a.l1 c
  have h13 : ∀ t c, mac t a.l3 a.l1 c = mac t a.l1 a.l3 c :=
    fun t c ↦ mac_comm t a.l3 a.l1 c
  have h23 : ∀ t c, mac t a.l3 a.l2 c = mac t a.l2 a.l3 c :=
    fun t c ↦ mac_comm t a.l3 a.l2 c
  simp only [squareCached, mul, mulUnreduced, mulRound, mulAccum, macWords_mul,
    h01, h02, h03, h12, h13, h23]

/-! ### Separated operand scanning (SOS) squaring -/

private theorem shl1_toNat (x : UInt64) : (x <<< 1).toNat = 2 * (x.toNat % 2 ^ 63) := by
  have hx := UInt64.toNat_lt x
  rw [UInt64.toNat_shiftLeft, show ((1 : UInt64).toNat % 64) = 1 from by decide,
    Nat.shiftLeft_eq]
  omega

private theorem shr63_toNat (x : UInt64) : (x >>> 63).toNat = x.toNat / 2 ^ 63 := by
  rw [UInt64.toNat_shiftRight, show ((63 : UInt64).toNat % 64) = 63 from by decide,
    Nat.shiftRight_eq_div_pow]

private theorem even_lor_bit {a b : ℕ} (hb : b ≤ 1) : (2 * a) ||| b = 2 * a + b := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [Nat.or_zero, Nat.add_zero]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.mul_mod_right]
      have hmod : (2 * a + 1) % 2 = 1 := by omega
      rw [hmod]
      decide
    | succ n =>
      have h1n : (1 : ℕ).testBit (n + 1) = false := by
        simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
      have h2a : (2 * a).testBit (n + 1) = a.testBit n := by
        rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide)]
      have h2a1 : (2 * a + 1).testBit (n + 1) = a.testBit n := by
        rw [Nat.testBit_succ, show (2 * a + 1) / 2 = a by omega]
      rw [h1n, Bool.or_false, h2a, h2a1]

private theorem shl1_or_shr63_toNat (x y : UInt64) :
    ((x <<< 1) ||| (y >>> 63)).toNat = 2 * (x.toNat % 2 ^ 63) + y.toNat / 2 ^ 63 := by
  have hy := UInt64.toNat_lt y
  rw [UInt64.toNat_or, shl1_toNat, shr63_toNat]
  exact even_lor_bit (by omega)

/-- One round of in-place low-half Montgomery reduction cancels the low limb and divides
by `2 ^ 64` exactly. -/
theorem reduceLowRound_spec (q : Limbs4) (negInv : UInt64) (t : Limbs4)
    (hnq : negInv.toNat * q.toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    2 ^ 64 * (reduceLowRound q negInv t).toNat =
      t.toNat + (montM t.l0 negInv).toNat * q.toNat := by
  have hmv : (montM t.l0 negInv).toNat = t.l0.toNat * negInv.toNat % 2 ^ 64 :=
    montM_toNat _ _
  obtain ⟨w0, u0, f0, g0⟩ := mac_spec t.l0 (montM t.l0 negInv) q.l0 0
  obtain ⟨w1, u1, f1, g1⟩ := mac_spec t.l1 (montM t.l0 negInv) q.l1 u0
  obtain ⟨w2, u2, f2, g2⟩ := mac_spec t.l2 (montM t.l0 negInv) q.l2 u1
  obtain ⟨w3, u3, f3, g3⟩ := mac_spec t.l3 (montM t.l0 negInv) q.l3 u2
  rw [UInt64.toNat_zero] at g0
  have hw0 : w0.toNat = 0 := by
    have hw := UInt64.toNat_lt w0
    rw [hmv] at g0
    exact montM_low_zero (UInt64.toNat_lt t.l0) (Limbs4.toNat_mod q) hnq
      (by rw [Nat.add_zero] at g0; exact g0) hw
  have hchain := carry_chain_sum g0 g1 g2 g3
  have hmul := mul_sum4 (montM t.l0 negInv).toNat q.l0.toNat q.l1.toNat q.l2.toNat q.l3.toNat
  change (montM t.l0 negInv).toNat * q.toNat = _ at hmul
  have hdef : reduceLowRound q negInv t = ⟨w1, w2, w3, u3⟩ := by
    simp only [reduceLowRound, f0, f1, f2, f3]
  rw [hdef]
  change 2 ^ 64 * (w1.toNat + 2 ^ 64 * w2.toNat + 2 ^ 128 * w3.toNat + 2 ^ 192 * u3.toNat) =
    (t.l0.toNat + 2 ^ 64 * t.l1.toNat + 2 ^ 128 * t.l2.toNat + 2 ^ 192 * t.l3.toNat) +
      (montM t.l0 negInv).toNat * q.toNat
  omega

/-- Four low-half Montgomery reduction rounds produce a four-limb value satisfying
`2 ^ 256 * t₄ = t₀ + M * q` with `M < 2 ^ 256`. -/
private theorem reduceLow4_spec (q : Limbs4) (negInv : UInt64) (t0 : Limbs4)
    (hnq : negInv.toNat * q.toNat % 2 ^ 64 = 2 ^ 64 - 1) :
    ∃ M : ℕ, M < 2 ^ 256 ∧
      2 ^ 256 * (reduceLowRound q negInv (reduceLowRound q negInv
        (reduceLowRound q negInv (reduceLowRound q negInv t0)))).toNat =
        t0.toNat + M * q.toNat := by
  set t1 := reduceLowRound q negInv t0
  set t2 := reduceLowRound q negInv t1
  set t3 := reduceLowRound q negInv t2
  set t4 := reduceLowRound q negInv t3
  have h0 : 2 ^ 64 * t1.toNat = t0.toNat + (montM t0.l0 negInv).toNat * q.toNat :=
    reduceLowRound_spec q negInv t0 hnq
  have h1 : 2 ^ 64 * t2.toNat = t1.toNat + (montM t1.l0 negInv).toNat * q.toNat :=
    reduceLowRound_spec q negInv t1 hnq
  have h2 : 2 ^ 64 * t3.toNat = t2.toNat + (montM t2.l0 negInv).toNat * q.toNat :=
    reduceLowRound_spec q negInv t2 hnq
  have h3 : 2 ^ 64 * t4.toNat = t3.toNat + (montM t3.l0 negInv).toNat * q.toNat :=
    reduceLowRound_spec q negInv t3 hnq
  have hm0 := UInt64.toNat_lt (montM t0.l0 negInv)
  have hm1 := UInt64.toNat_lt (montM t1.l0 negInv)
  have hm2 := UInt64.toNat_lt (montM t2.l0 negInv)
  have hm3 := UInt64.toNat_lt (montM t3.l0 negInv)
  refine ⟨(montM t0.l0 negInv).toNat + 2 ^ 64 * (montM t1.l0 negInv).toNat +
      2 ^ 128 * (montM t2.l0 negInv).toNat + 2 ^ 192 * (montM t3.l0 negInv).toNat, by omega, ?_⟩
  have hmul : ((montM t0.l0 negInv).toNat + 2 ^ 64 * (montM t1.l0 negInv).toNat +
      2 ^ 128 * (montM t2.l0 negInv).toNat + 2 ^ 192 * (montM t3.l0 negInv).toNat) * q.toNat =
      (montM t0.l0 negInv).toNat * q.toNat + 2 ^ 64 * ((montM t1.l0 negInv).toNat * q.toNat) +
      2 ^ 128 * ((montM t2.l0 negInv).toNat * q.toNat) +
      2 ^ 192 * ((montM t3.l0 negInv).toNat * q.toNat) := by ring
  rw [hmul]
  omega

private theorem square4_expand (a0 a1 a2 a3 B : ℕ) :
    (a0 + B * a1 + B ^ 2 * a2 + B ^ 3 * a3) * (a0 + B * a1 + B ^ 2 * a2 + B ^ 3 * a3) =
      B * (2 * (a0 * a1 + B * (a0 * a2) + B ^ 2 * (a0 * a3 + a1 * a2) +
        B ^ 3 * (a1 * a3) + B ^ 4 * (a2 * a3))) +
      a0 * a0 + B ^ 2 * (a1 * a1) + B ^ 4 * (a2 * a2) + B ^ 6 * (a3 * a3) := by
  ring

/-- SOS Montgomery squaring is canonical and computes `a ^ 2 * (2 ^ 256)⁻¹ mod q`. -/
theorem squareSos_spec (q : Limbs4) (negInv : UInt64) (a : Limbs4)
    (hnq : negInv.toNat * q.toNat % 2 ^ 64 = 2 ^ 64 - 1) (haq : a.toNat < q.toNat) :
    (squareSos q negInv a).toNat < q.toNat ∧
      2 ^ 256 * (squareSos q negInv a).toNat ≡ a.toNat * a.toNat [MOD q.toNat] := by
  have hp01 := mulHi_spec a.l0 a.l1
  obtain ⟨r2, c2, e2, h2⟩ := mac_spec 0 a.l0 a.l2 (mulHi a.l0 a.l1)
  obtain ⟨r3a, r4a, e3a, h3a⟩ := mac_spec 0 a.l0 a.l3 c2
  obtain ⟨r3b, c3b, e3b, h3b⟩ := mac_spec r3a a.l1 a.l2 0
  obtain ⟨r4b, r5a, e4b, h4b⟩ := mac_spec r4a a.l1 a.l3 c3b
  obtain ⟨r5b, r6a, e5b, h5b⟩ := mac_spec r5a a.l2 a.l3 0
  rw [UInt64.toNat_zero] at h2 h3a h3b h5b
  have hoff : (a.l0 * a.l1).toNat + 2 ^ 64 * r2.toNat + 2 ^ 128 * r3b.toNat +
      2 ^ 192 * r4b.toNat + 2 ^ 256 * r5b.toNat + 2 ^ 320 * r6a.toNat =
      a.l0.toNat * a.l1.toNat + 2 ^ 64 * (a.l0.toNat * a.l2.toNat) +
      2 ^ 128 * (a.l0.toNat * a.l3.toNat + a.l1.toNat * a.l2.toNat) +
      2 ^ 192 * (a.l1.toNat * a.l3.toNat) + 2 ^ 256 * (a.l2.toNat * a.l3.toNat) := by
    omega
  let d7 := r6a >>> 63
  let d6 := (r6a <<< 1) ||| (r5b >>> 63)
  let d5 := (r5b <<< 1) ||| (r4b >>> 63)
  let d4 := (r4b <<< 1) ||| (r3b >>> 63)
  let d3 := (r3b <<< 1) ||| (r2 >>> 63)
  let d2 := (r2 <<< 1) ||| ((a.l0 * a.l1) >>> 63)
  let d1 := (a.l0 * a.l1) <<< 1
  have hd7 : d7.toNat = r6a.toNat / 2 ^ 63 := shr63_toNat r6a
  have hd6 : d6.toNat = 2 * (r6a.toNat % 2 ^ 63) + r5b.toNat / 2 ^ 63 :=
    shl1_or_shr63_toNat r6a r5b
  have hd5 : d5.toNat = 2 * (r5b.toNat % 2 ^ 63) + r4b.toNat / 2 ^ 63 :=
    shl1_or_shr63_toNat r5b r4b
  have hd4 : d4.toNat = 2 * (r4b.toNat % 2 ^ 63) + r3b.toNat / 2 ^ 63 :=
    shl1_or_shr63_toNat r4b r3b
  have hd3 : d3.toNat = 2 * (r3b.toNat % 2 ^ 63) + r2.toNat / 2 ^ 63 :=
    shl1_or_shr63_toNat r3b r2
  have hd2 : d2.toNat = 2 * (r2.toNat % 2 ^ 63) + (a.l0 * a.l1).toNat / 2 ^ 63 :=
    shl1_or_shr63_toNat r2 (a.l0 * a.l1)
  have hd1 : d1.toNat = 2 * ((a.l0 * a.l1).toNat % 2 ^ 63) := shl1_toNat (a.l0 * a.l1)
  have hdbl : d1.toNat + 2 ^ 64 * d2.toNat + 2 ^ 128 * d3.toNat + 2 ^ 192 * d4.toNat +
      2 ^ 256 * d5.toNat + 2 ^ 320 * d6.toNat + 2 ^ 384 * d7.toNat =
      2 * ((a.l0 * a.l1).toNat + 2 ^ 64 * r2.toNat + 2 ^ 128 * r3b.toNat +
        2 ^ 192 * r4b.toNat + 2 ^ 256 * r5b.toNat + 2 ^ 320 * r6a.toNat) := by
    omega
  have hp00 := mulHi_spec a.l0 a.l0
  have hp11 := mulHi_spec a.l1 a.l1
  have hp22 := mulHi_spec a.l2 a.l2
  have hp33 := mulHi_spec a.l3 a.l3
  obtain ⟨s1, k1, f1, g1, hk1⟩ := adc_spec d1 (mulHi a.l0 a.l0) 0 (by decide)
  obtain ⟨s2, k2, f2, g2, hk2⟩ := adc_spec d2 (a.l1 * a.l1) k1 hk1
  obtain ⟨s3, k3, f3, g3, hk3⟩ := adc_spec d3 (mulHi a.l1 a.l1) k2 hk2
  obtain ⟨s4, k4, f4, g4, hk4⟩ := adc_spec d4 (a.l2 * a.l2) k3 hk3
  obtain ⟨s5, k5, f5, g5, hk5⟩ := adc_spec d5 (mulHi a.l2 a.l2) k4 hk4
  obtain ⟨s6, k6, f6, g6, hk6⟩ := adc_spec d6 (a.l3 * a.l3) k5 hk5
  rw [UInt64.toNat_zero] at g1
  have hdiag : (a.l0 * a.l0).toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat +
      2 ^ 192 * s3.toNat + 2 ^ 256 * s4.toNat + 2 ^ 320 * s5.toNat +
      2 ^ 384 * s6.toNat + 2 ^ 448 * (d7.toNat + (mulHi a.l3 a.l3).toNat + k6.toNat) =
      2 ^ 64 * (d1.toNat + 2 ^ 64 * d2.toNat + 2 ^ 128 * d3.toNat + 2 ^ 192 * d4.toNat +
        2 ^ 256 * d5.toNat + 2 ^ 320 * d6.toNat + 2 ^ 384 * d7.toNat) +
      a.l0.toNat * a.l0.toNat + 2 ^ 128 * (a.l1.toNat * a.l1.toNat) +
      2 ^ 256 * (a.l2.toNat * a.l2.toNat) + 2 ^ 384 * (a.l3.toNat * a.l3.toNat) := by
    omega
  have hsq : a.toNat * a.toNat =
      2 ^ 64 * (2 * (a.l0.toNat * a.l1.toNat + 2 ^ 64 * (a.l0.toNat * a.l2.toNat) +
        2 ^ 128 * (a.l0.toNat * a.l3.toNat + a.l1.toNat * a.l2.toNat) +
        2 ^ 192 * (a.l1.toNat * a.l3.toNat) + 2 ^ 256 * (a.l2.toNat * a.l3.toNat))) +
      a.l0.toNat * a.l0.toNat + 2 ^ 128 * (a.l1.toNat * a.l1.toNat) +
      2 ^ 256 * (a.l2.toNat * a.l2.toNat) + 2 ^ 384 * (a.l3.toNat * a.l3.toNat) := by
    have hpow2 : (2 ^ 64 : ℕ) ^ 2 = 2 ^ 128 := by
      rw [show (128 : ℕ) = 64 * 2 from rfl, Nat.pow_mul]
    have hpow3 : (2 ^ 64 : ℕ) ^ 3 = 2 ^ 192 := by
      rw [show (192 : ℕ) = 64 * 3 from rfl, Nat.pow_mul]
    have hpow4 : (2 ^ 64 : ℕ) ^ 4 = 2 ^ 256 := by
      rw [show (256 : ℕ) = 64 * 4 from rfl, Nat.pow_mul]
    have hpow6 : (2 ^ 64 : ℕ) ^ 6 = 2 ^ 384 := by
      rw [show (384 : ℕ) = 64 * 6 from rfl, Nat.pow_mul]
    have h := square4_expand a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat (2 ^ 64)
    rw [hpow2, hpow3, hpow4, hpow6] at h
    rw [Limbs4.toNat]
    exact h
  have hwide : (a.l0 * a.l0).toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat +
      2 ^ 192 * s3.toNat + 2 ^ 256 * s4.toNat + 2 ^ 320 * s5.toNat +
      2 ^ 384 * s6.toNat + 2 ^ 448 * (d7.toNat + (mulHi a.l3 a.l3).toNat + k6.toNat) =
      a.toNat * a.toNat := by
    rw [hdiag, hdbl, hoff, ← hsq]
  have ha_lt : a.toNat < 2 ^ 256 := Limbs4.toNat_lt a
  have hsq_lt : a.toNat * a.toNat < 2 ^ 512 := by
    rw [show (512 : ℕ) = 256 + 256 from rfl, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha_lt ha_lt
  have hs7_lt : d7.toNat + (mulHi a.l3 a.l3).toNat + k6.toNat < 2 ^ 64 := by omega
  have hs7 : (d7 + mulHi a.l3 a.l3 + k6).toNat =
      d7.toNat + (mulHi a.l3 a.l3).toNat + k6.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add,
      Nat.mod_eq_of_lt (by omega : d7.toNat + (mulHi a.l3 a.l3).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt hs7_lt]
  let lo4 : Limbs4 := ⟨a.l0 * a.l0, s1, s2, s3⟩
  let hi4 : Limbs4 := ⟨s4, s5, s6, d7 + mulHi a.l3 a.l3 + k6⟩
  have hsplit : lo4.toNat + 2 ^ 256 * hi4.toNat = a.toNat * a.toNat := by
    change ((a.l0 * a.l0).toNat + 2 ^ 64 * s1.toNat + 2 ^ 128 * s2.toNat + 2 ^ 192 * s3.toNat) +
      2 ^ 256 * (s4.toNat + 2 ^ 64 * s5.toNat + 2 ^ 128 * s6.toNat +
        2 ^ 192 * (d7 + mulHi a.l3 a.l3 + k6).toNat) = a.toNat * a.toNat
    rw [hs7]
    omega
  obtain ⟨M, hM, hred⟩ := reduceLow4_spec q negInv lo4 hnq
  set t4 := reduceLowRound q negInv (reduceLowRound q negInv
    (reduceLowRound q negInv (reduceLowRound q negInv lo4)))
  obtain ⟨z0, z1, z2, z3, z4, eadd, _, hadd⟩ := addLimbs_spec t4 hi4
  have hst : (⟨z0, z1, z2, z3, z4⟩ : State5).toNat = t4.toNat + hi4.toNat := by
    rw [State5.toNat]
    exact hadd
  have hcomb : 2 ^ 256 * (⟨z0, z1, z2, z3, z4⟩ : State5).toNat =
      a.toNat * a.toNat + M * q.toNat := by
    rw [hst, Nat.mul_add, hred]
    omega
  have hq_lt : q.toNat < 2 ^ 256 := Limbs4.toNat_lt q
  have hbound : (⟨z0, z1, z2, z3, z4⟩ : State5).toNat < 2 * q.toNat := by
    have h1 : a.toNat * a.toNat < 2 ^ 256 * q.toNat :=
      Nat.mul_lt_mul_of_lt_of_lt (haq.trans hq_lt) haq
    have h2 : M * q.toNat < 2 ^ 256 * q.toNat :=
      Nat.mul_lt_mul_of_pos_right hM (by omega)
    omega
  have hmod : 2 ^ 256 * (⟨z0, z1, z2, z3, z4⟩ : State5).toNat ≡
      a.toNat * a.toNat [MOD q.toNat] := by
    change (2 ^ 256 * (⟨z0, z1, z2, z3, z4⟩ : State5).toNat) % q.toNat = _
    rw [hcomb, Nat.add_mul_mod_self_right]
  have hdef : squareSos q negInv a = condSubWide q ⟨z0, z1, z2, z3, z4⟩ := by
    dsimp only [d1, d2, d3, d4, d5, d6, d7, lo4, hi4, t4] at f1 f2 f3 f4 f5 f6 eadd
    simp only [squareSos, e2, e3a, e3b, e4b, e5b, f1, f2, f3, f4, f5, f6, eadd]
  rw [hdef]
  exact mul_finish q ⟨z0, z1, z2, z3, z4⟩ hbound hmod

/-- SOS squaring agrees with CIOS self-multiplication on canonical inputs. -/
theorem squareSos_eq_mul (q : Limbs4) (negInv : UInt64) (a : Limbs4)
    (hnq : negInv.toNat * q.toNat % 2 ^ 64 = 2 ^ 64 - 1) (haq : a.toNat < q.toNat) :
    squareSos q negInv a = mul q negInv a a := by
  obtain ⟨hsq_lt, hsq_mod⟩ := squareSos_spec q negInv a hnq haq
  obtain ⟨hmul_lt, hmul_mod⟩ := mul_spec q negInv a a hnq haq
  have hodd : q.toNat % 2 = 1 := by
    by_contra h
    have heven : q.toNat = 2 * (q.toNat / 2) := by omega
    have hmul2 : negInv.toNat * q.toNat = 2 * (negInv.toNat * (q.toNat / 2)) := by
      conv_lhs => rw [heven]
      ring
    omega
  have hcop : Nat.Coprime q.toNat (2 ^ 256) :=
    (Nat.Coprime.pow_left 256 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd))).symm
  have hcong : (squareSos q negInv a).toNat ≡ (mul q negInv a a).toNat [MOD q.toNat] :=
    Nat.ModEq.cancel_left_of_coprime hcop (hsq_mod.trans hmul_mod.symm)
  apply Limbs4.ext_of_toNat
  change (squareSos q negInv a).toNat % q.toNat = (mul q negInv a a).toNat % q.toNat at hcong
  rwa [Nat.mod_eq_of_lt hsq_lt, Nat.mod_eq_of_lt hmul_lt] at hcong

end Native64x4
end Montgomery
