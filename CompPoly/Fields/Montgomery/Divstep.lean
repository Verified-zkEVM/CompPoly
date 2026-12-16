/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Georgios Raikos
-/
module

public import CompPoly.Fields.Montgomery.DivstepDefs

/-!
# Word-sized divsteps: coefficient bounds and signed-word agreement

Unfolding lemmas for `gcdInner` of `Montgomery/DivstepDefs`, the transition-matrix entry
bound, and signed-word agreement (`gcdInnerWord_eq_gcdInner`, `gcdInnerFast_eq_gcdInner`).
While the doubled row sums stay below `2^63`, `gcdInnerWord` and `gcdInnerFast` agree with
`gcdInner`. A chunk of at most 31 divsteps from the identity matrix keeps `|f| + |g| ≤ 2^31`
in each row. That bound keeps both the signed-word divstep operations exact and the
multi-limb linear combinations within mac width.
-/

@[expose] public section

namespace Montgomery

/-- Unfolding of the empty divstep run. -/
theorem gcdInner_zero (a b : UInt64) (f0 g0 f1 g1 : Int) :
    gcdInner 0 a b f0 g0 f1 g1 = (a, b, f0, g0, f1, g1) := rfl

/-- Unfolding of one divstep. -/
theorem gcdInner_succ (rounds : Nat) (a b : UInt64) (f0 g0 f1 g1 : Int) :
    gcdInner (rounds + 1) a b f0 g0 f1 g1 =
      if a &&& 1 == 0 then
        gcdInner rounds (a >>> 1) b f0 g0 (f1 * 2) (g1 * 2)
      else if a < b then
        gcdInner rounds ((b - a) >>> 1) a (f1 - f0) (g1 - g0) (f0 * 2) (g0 * 2)
      else
        gcdInner rounds ((a - b) >>> 1) b (f0 - f1) (g0 - g1) (f1 * 2) (g1 * 2) := by
  simp only [gcdInner]
  by_cases h1 : a &&& 1 == 0
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : a < b
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]

/-- Transition entries at most double per divstep. -/
theorem gcdInner_natAbs_le {rounds : Nat} {a b a' b' : UInt64}
    {f0 g0 f1 g1 f0' g0' f1' g1' : Int} {n : Nat}
    (h0 : f0.natAbs + g0.natAbs ≤ n) (h1 : f1.natAbs + g1.natAbs ≤ n)
    (heq : gcdInner rounds a b f0 g0 f1 g1 = (a', b', f0', g0', f1', g1')) :
    f0'.natAbs + g0'.natAbs ≤ 2 ^ rounds * n ∧
      f1'.natAbs + g1'.natAbs ≤ 2 ^ rounds * n := by
  induction rounds generalizing a b f0 g0 f1 g1 n with
  | zero =>
    rw [gcdInner_zero] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨-, -, rfl, rfl, rfl, rfl⟩ := heq
    rw [Nat.pow_zero, Nat.one_mul]
    exact ⟨h0, h1⟩
  | succ k ih =>
    have step : ∀ {A B : UInt64} {F0 G0 F1 G1 : Int},
        F0.natAbs + G0.natAbs ≤ 2 * n → F1.natAbs + G1.natAbs ≤ 2 * n →
        gcdInner k A B F0 G0 F1 G1 = (a', b', f0', g0', f1', g1') →
        f0'.natAbs + g0'.natAbs ≤ 2 ^ (k + 1) * n ∧
          f1'.natAbs + g1'.natAbs ≤ 2 ^ (k + 1) * n := by
      intro A B F0 G0 F1 G1 hF hG hEq
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact ih hF hG hEq
    rw [gcdInner_succ] at heq
    split at heq
    · exact step (by omega) (by omega) heq
    · split at heq
      · exact step (by omega) (by omega) heq
      · exact step (by omega) (by omega) heq

/-- Chunks of at most 31 divsteps satisfy the linear-combination bound. -/
theorem gcdInner_natAbs_le_31 {rounds : Nat} (h31 : rounds ≤ 31) {a b a' b' : UInt64}
    {f0' g0' f1' g1' : Int}
    (heq : gcdInner rounds a b 1 0 0 1 = (a', b', f0', g0', f1', g1')) :
    f0'.natAbs + g0'.natAbs ≤ 2 ^ 31 ∧ f1'.natAbs + g1'.natAbs ≤ 2 ^ 31 := by
  have h := gcdInner_natAbs_le (n := 1) (by decide) (by decide) heq
  have hle : 2 ^ rounds ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) h31
  omega

private theorem toInt_sub_of_natAbs_add_lt {x y : Int64}
    (hxy : x.toInt.natAbs + y.toInt.natAbs < 2 ^ 63) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem toInt_mul_two_of_natAbs_lt {x : Int64} (hx : 2 * x.toInt.natAbs < 2 ^ 63) :
    (x * 2).toInt = x.toInt * 2 := by
  rw [Int64.toInt_mul, show (2 : Int64).toInt = 2 from rfl]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `gcdInnerWord` agrees with `gcdInner` while the doubled row sums stay below `2 ^ 63`. -/
theorem gcdInnerWord_eq_gcdInner {rounds : Nat} {a b : UInt64} {f0 g0 f1 g1 : Int64} {n : Nat}
    (h0 : f0.toInt.natAbs + g0.toInt.natAbs ≤ n)
    (h1 : f1.toInt.natAbs + g1.toInt.natAbs ≤ n)
    (hbound : 2 ^ rounds * n < 2 ^ 63) :
    gcdInnerWord rounds a b f0 g0 f1 g1 =
      gcdInner rounds a b f0.toInt g0.toInt f1.toInt g1.toInt := by
  induction rounds generalizing a b f0 g0 f1 g1 n with
  | zero => rfl
  | succ k ih =>
    have hbound' : 2 ^ k * (2 * n) < 2 ^ 63 := by rwa [Nat.pow_succ, Nat.mul_assoc] at hbound
    have h2n : 2 * n < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)) hbound'
    have step {A B : UInt64} {F0 G0 F1 G1 : Int64} {x0 y0 x1 y1 : Int}
        (hf0 : F0.toInt = x0) (hg0 : G0.toInt = y0)
        (hf1 : F1.toInt = x1) (hg1 : G1.toInt = y1)
        (hF : x0.natAbs + y0.natAbs ≤ 2 * n) (hG : x1.natAbs + y1.natAbs ≤ 2 * n) :
        gcdInnerWord k A B F0 G0 F1 G1 = gcdInner k A B x0 y0 x1 y1 := by
      subst hf0 hg0 hf1 hg1
      exact ih hF hG hbound'
    rw [gcdInnerWord, gcdInner_succ]
    split
    · exact step rfl rfl (toInt_mul_two_of_natAbs_lt (by omega))
        (toInt_mul_two_of_natAbs_lt (by omega)) (by omega) (by omega)
    · split <;> exact step (toInt_sub_of_natAbs_add_lt (by omega))
        (toInt_sub_of_natAbs_add_lt (by omega)) (toInt_mul_two_of_natAbs_lt (by omega))
        (toInt_mul_two_of_natAbs_lt (by omega)) (by omega) (by omega)

/-- `gcdInnerFast` agrees with `gcdInner` while the doubled row sums stay below `2 ^ 63`. -/
theorem gcdInnerFast_eq_gcdInner {rounds : Nat} {a b : UInt64} {f0 g0 f1 g1 : Int} {n : Nat}
    (h0 : f0.natAbs + g0.natAbs ≤ n) (h1 : f1.natAbs + g1.natAbs ≤ n)
    (hbound : 2 ^ rounds * n < 2 ^ 63) :
    gcdInnerFast rounds a b f0 g0 f1 g1 = gcdInner rounds a b f0 g0 f1 g1 := by
  have hn : n < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos rounds)) hbound
  have hof {x y : Int} (h : x.natAbs + y.natAbs ≤ n) :
      (Int64.ofInt x).toInt = x ∧ (Int64.ofInt y).toInt = y :=
    ⟨Int64.toInt_ofInt_of_le (by omega) (by omega),
      Int64.toInt_ofInt_of_le (by omega) (by omega)⟩
  obtain ⟨hf0, hg0⟩ := hof h0
  obtain ⟨hf1, hg1⟩ := hof h1
  rw [gcdInnerFast, gcdInnerWord_eq_gcdInner (n := n) (by rwa [hf0, hg0]) (by rwa [hf1, hg1])
    hbound, hf0, hg0, hf1, hg1]

/-- For at most 31 divsteps from the identity matrix, `gcdInnerFast` agrees with `gcdInner`. -/
theorem gcdInnerFast_eq_gcdInner_31 {rounds : Nat} (h31 : rounds ≤ 31) (a b : UInt64) :
    gcdInnerFast rounds a b 1 0 0 1 = gcdInner rounds a b 1 0 0 1 := by
  have hle : 2 ^ rounds ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) h31
  exact gcdInnerFast_eq_gcdInner (n := 1) (by decide) (by decide) (by omega)

/-- Chunks of at most 31 signed-word divsteps satisfy the linear-combination bound. -/
theorem gcdInnerFast_natAbs_le_31 {rounds : Nat} (h31 : rounds ≤ 31) {a b a' b' : UInt64}
    {f0' g0' f1' g1' : Int}
    (heq : gcdInnerFast rounds a b 1 0 0 1 = (a', b', f0', g0', f1', g1')) :
    f0'.natAbs + g0'.natAbs ≤ 2 ^ 31 ∧ f1'.natAbs + g1'.natAbs ≤ 2 ^ 31 :=
  gcdInner_natAbs_le_31 h31 ((gcdInnerFast_eq_gcdInner_31 h31 a b).symm.trans heq)

end Montgomery
