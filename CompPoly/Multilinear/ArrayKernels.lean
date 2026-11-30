/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Multilinear.Basic

/-!
# Array kernels for multilinear evaluation

Two kernels on hypercube tables, each proved equal to its specification in
`CompPoly.Multilinear.Basic`:

* `CMlPolynomialEval.evalMleFold p x` evaluates the multilinear extension of `p` at `x` by
  folding one variable at a time inside one array. A layer at `r` sets entry `j` to
  `a[2j] + r * (a[2j+1] - a[2j])`, one multiplication per pair, and reads both entries before
  it overwrites any of them. `evalMleFold_eq_evalMle` proves it equal to `evalMle`.
* `CMlPolynomialEval.lagrangeBasisFast w` builds the table `k ↦ eq̃(w, k)` by doubling. Round
  `i` splits each of the first `2^i` entries `v` into `v - v * w[i]` and `v * w[i]`. That is
  one multiplication per new entry and `2^n - 1` in total. `lagrangeBasisFast_eq_lagrangeBasis`
  proves it equal to `lagrangeBasis`, which computes a product of `n` factors per entry.

Both use the little-endian convention of `CMlPolynomialEval`: coordinate `j` of a point binds
bit `j` of a table index.
-/

public section

namespace CompPoly

namespace CMlPolynomialEval

variable {R : Type*} {n : ℕ} [CommRing R]

/-! ### The in-place fold -/

/-- `c` steps of one fold layer at `r`, from index `j`. Step `j` reads entries `2j` and
`2j + 1` and then sets entry `j` to `a[2j] + r * (a[2j+1] - a[2j])`. -/
@[specialize] private def foldLayer (r : R) : ℕ → ℕ → Array R → Array R
  | 0, _, a => a
  | c + 1, j, a =>
    let x := a.getD (2 * j) 0
    let y := a.getD (2 * j + 1) 0
    foldLayer r c (j + 1) (a.set! j (x + r * (y - x)))

/-- `k` fold layers at `u[i], u[i + 1], …`, the first on a table of length `len`. -/
@[specialize] private def foldLayers (u : Array R) : ℕ → ℕ → ℕ → Array R → Array R
  | 0, _, _, a => a
  | k + 1, i, len, a =>
    foldLayers u k (i + 1) (len / 2) (foldLayer (u.getD i 0) (len / 2) 0 a)

/-- Evaluate the multilinear extension of a hypercube table by folding it in place, one
variable at a time, low variable first. It computes `evalMle p x` with one multiplication per
pair and a single array, which it copies only if `p` is shared. -/
@[inline, specialize] def evalMleFold (p : CMlPolynomialEval R n) (x : Vector R n) : R :=
  (foldLayers x.toArray n 0 (2 ^ n) p.toArray).getD 0 0

/-! ### The `eq` table by doubling -/

/-- `c` steps of one doubling round at `ui` on a prefix of length `len`, from index `k`. Step
`k` reads `v := t[k]`, sets entry `k + len` to `v * ui`, and sets entry `k` to `v - v * ui`. -/
@[specialize] private def doubleLayer (ui : R) (len : ℕ) : ℕ → ℕ → Array R → Array R
  | 0, _, t => t
  | c + 1, k, t =>
    let v := t.getD k 0
    let h := v * ui
    doubleLayer ui len c (k + 1) ((t.set! (k + len) h).set! k (v - h))

/-- `k` doubling rounds at `u[i], u[i + 1], …`, the first on a prefix of length `len`. -/
@[specialize] private def doubleLayers (u : Array R) : ℕ → ℕ → ℕ → Array R → Array R
  | 0, _, _, t => t
  | k + 1, i, len, t =>
    doubleLayers u k (i + 1) (2 * len) (doubleLayer (u.getD i 0) len len 0 t)

/-- A doubling round keeps the array size. -/
private theorem size_doubleLayer (ui : R) (len : ℕ) :
    ∀ (c k : ℕ) (t : Array R), (doubleLayer ui len c k t).size = t.size
  | 0, _, _ => rfl
  | c + 1, k, t => by
    rw [doubleLayer, size_doubleLayer ui len c]
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- Doubling rounds keep the array size. -/
private theorem size_doubleLayers (u : Array R) :
    ∀ (k i len : ℕ) (t : Array R), (doubleLayers u k i len t).size = t.size
  | 0, _, _, _ => rfl
  | k + 1, i, len, t => by
    rw [doubleLayers, size_doubleLayers u k, size_doubleLayer]

/-- The table `k ↦ eq̃(w, k)` of length `2 ^ n`, built by doubling with one multiplication
per new entry. It equals `lagrangeBasis w` (`lagrangeBasisFast_eq_lagrangeBasis`). -/
@[inline, specialize] def lagrangeBasisFast (w : Vector R n) : Vector R (2 ^ n) :=
  ⟨doubleLayers w.toArray n 0 1 ((Array.replicate (2 ^ n) 0).set! 0 1), by
    rw [size_doubleLayers, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds,
      Array.size_replicate]⟩

/-! ### Correctness of the fold -/

omit [CommRing R] in
private theorem getD_set! (a : Array R) (i j : ℕ) (v d : R) :
    (a.set! i v).getD j d = if i = j ∧ i < a.size then v else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

private theorem size_foldLayer (r : R) :
    ∀ (c j : ℕ) (a : Array R), (foldLayer r c j a).size = a.size
  | 0, _, _ => rfl
  | c + 1, j, a => by
    rw [foldLayer, size_foldLayer r c]
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- Steps `j, …, j + c - 1` of a layer write the folded pairs of the layer's input `a0`, as
long as the entries from `j` on still hold `a0`. -/
private theorem getD_foldLayer (r : R) (a0 : Array R) :
    ∀ (c j : ℕ) (a : Array R), j + c ≤ a.size → (∀ m, j ≤ m → a.getD m 0 = a0.getD m 0) →
      ∀ k, (foldLayer r c j a).getD k 0 =
        if j ≤ k ∧ k < j + c then
          a0.getD (2 * k) 0 + r * (a0.getD (2 * k + 1) 0 - a0.getD (2 * k) 0)
        else a.getD k 0
  | 0, j, a, _, _, k => by
    rw [foldLayer, ite_eq_right (by omega)]
  | c + 1, j, a, hsize, ha, k => by
    rw [foldLayer]
    have hsize' : (j + 1) + c ≤ (a.set! j
        (a.getD (2 * j) 0 + r * (a.getD (2 * j + 1) 0 - a.getD (2 * j) 0))).size := by
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      omega
    rw [getD_foldLayer r a0 c (j + 1) _ hsize' (fun m hm ↦ by
      rw [getD_set!, ite_eq_right (by omega), ha m (by omega)])]
    rw [getD_set!, ha (2 * j) (by omega), ha (2 * j + 1) (by omega)]
    by_cases h1 : j + 1 ≤ k ∧ k < j + 1 + c
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : k = j
      · subst h2
        rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- One layer at `r` computes `evalMleStep` on the first `2 ^ (m + 1)` entries. -/
private theorem getD_foldLayer_evalMleStep {m : ℕ} (values : Vector R (2 ^ (m + 1))) (r : R)
    (a : Array R) (hsize : 2 ^ (m + 1) ≤ a.size)
    (ha : ∀ k (hk : k < 2 ^ (m + 1)), a.getD k 0 = values[k]) (k : ℕ) (hk : k < 2 ^ m) :
    (foldLayer r (2 ^ m) 0 a).getD k 0 = (evalMleStep values r)[k] := by
  rw [getD_foldLayer r a (2 ^ m) 0 a (by rw [pow_succ] at hsize; omega) (fun _ _ ↦ rfl),
    ite_eq_left ⟨Nat.zero_le _, by omega⟩, ha (2 * k) (by rw [pow_succ]; omega),
    ha (2 * k + 1) (by rw [pow_succ]; omega)]
  simp only [evalMleStep, Vector.getElem_ofFn, Vector.get_eq_getElem]
  ring

/-- `m` fold layers from `u[i]` evaluate the table held in the first `2 ^ m` entries. -/
private theorem getD_foldLayers (u : Array R) :
    ∀ (m : ℕ) (values : Vector R (2 ^ m)) (x : Vector R m) (i : ℕ) (a : Array R),
      (∀ j (hj : j < m), u.getD (i + j) 0 = x[j]) → 2 ^ m ≤ a.size →
      (∀ k (hk : k < 2 ^ m), a.getD k 0 = values[k]) →
      (foldLayers u m i (2 ^ m) a).getD 0 0 = evalMleValues values x
  | 0, values, x, i, a, _, _, ha => by
    rw [foldLayers, ha 0 (by norm_num)]
    rfl
  | m + 1, values, x, i, a, hu, hsize, ha => by
    rw [foldLayers, show 2 ^ (m + 1) / 2 = 2 ^ m by rw [pow_succ]; omega]
    have hx : x.head = u.getD i 0 := by
      have h0 := hu 0 (by omega)
      rw [Nat.add_zero] at h0
      rw [h0]
      rfl
    show _ = evalMleValues (evalMleStep values x.head) x.tail
    rw [hx]
    refine getD_foldLayers u m _ x.tail (i + 1) _ (fun j hj ↦ ?_) ?_ ?_
    · rw [show i + 1 + j = i + (j + 1) by omega, hu (j + 1) (by omega)]
      simp [Vector.tail, Nat.add_comm j 1]
    · rw [size_foldLayer]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hsize
    · exact getD_foldLayer_evalMleStep values _ a hsize ha

/-- The in-place fold computes `evalMle`. -/
@[simp] theorem evalMleFold_eq_evalMle (p : CMlPolynomialEval R n) (x : Vector R n) :
    evalMleFold p x = evalMle p x :=
  getD_foldLayers x.toArray n p x 0 p.toArray (fun j hj ↦ by simp [hj])
    (by simp) (fun k hk ↦ by simp [hk])

/-! ### Correctness of the `eq` table -/

/-- The product of `u[j]` over the set bits `j < i` of `m`, and of `1 - u[j]` over the clear
ones: the entries of the table after `i` doubling rounds. -/
private def eqPrefix (u : Array R) (i m : ℕ) : R :=
  ∏ j ∈ Finset.range i, if m.testBit j then u.getD j 0 else 1 - u.getD j 0

/-- Steps `k, …, k + c - 1` of a doubling round write the split entries of the round's input
`t0`, as long as the entries from `k` to `len` still hold `t0`. -/
private theorem getD_doubleLayer (ui : R) (len : ℕ) (t0 : Array R) :
    ∀ (c k : ℕ) (t : Array R), k + c ≤ len → 2 * len ≤ t.size →
      (∀ m, k ≤ m → m < len → t.getD m 0 = t0.getD m 0) →
      ∀ m, (doubleLayer ui len c k t).getD m 0 =
        if k ≤ m ∧ m < k + c then t0.getD m 0 - t0.getD m 0 * ui
        else if k + len ≤ m ∧ m < k + c + len then t0.getD (m - len) 0 * ui
        else t.getD m 0
  | 0, k, t, _, _, _, m => by
    rw [doubleLayer, ite_eq_right (by omega), ite_eq_right (by omega)]
  | c + 1, k, t, hc, hsize, ht, m => by
    rw [doubleLayer]
    have hsize' : 2 * len ≤ ((t.set! (k + len) (t.getD k 0 * ui)).set! k
        (t.getD k 0 - t.getD k 0 * ui)).size := by
      simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      exact hsize
    rw [getD_doubleLayer ui len t0 c (k + 1) _ (by omega) hsize' (fun m' hm' hm'' ↦ by
      rw [getD_set!, ite_eq_right (by omega), getD_set!, ite_eq_right (by omega),
        ht m' (by omega) hm''])]
    rw [getD_set!, getD_set!, ht k le_rfl (by omega)]
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    by_cases h1 : k + 1 ≤ m ∧ m < k + 1 + c
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    rw [ite_eq_right h1]
    by_cases h2 : k + 1 + len ≤ m ∧ m < k + 1 + c + len
    · rw [ite_eq_left h2, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [ite_eq_right h2]
    by_cases h3 : k = m
    · subst h3
      rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (by omega)]
    rw [ite_eq_right (by omega)]
    by_cases h4 : k + len = m
    · subst h4
      rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_right (by omega), ite_eq_left (by omega),
        show k + len - len = k by omega]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A doubling round at `u[i]` takes the table after `i` rounds to the table after `i + 1`. -/
private theorem getD_doubleLayer_eqPrefix (u : Array R) (i : ℕ) (t : Array R)
    (hsize : 2 ^ (i + 1) ≤ t.size) (ht : ∀ m < 2 ^ i, t.getD m 0 = eqPrefix u i m)
    (m : ℕ) (hm : m < 2 ^ (i + 1)) :
    (doubleLayer (u.getD i 0) (2 ^ i) (2 ^ i) 0 t).getD m 0 = eqPrefix u (i + 1) m := by
  rw [pow_succ] at hsize hm
  rw [getD_doubleLayer (u.getD i 0) (2 ^ i) t (2 ^ i) 0 t (by omega) (by omega)
    (fun _ _ _ ↦ rfl)]
  simp only [eqPrefix, Finset.prod_range_succ]
  by_cases hlo : m < 2 ^ i
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ht m hlo, eqPrefix]
    simp only [Nat.testBit_lt_two_pow hlo, Bool.false_eq_true, ↓reduceIte]
    ring
  · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, ht (m - 2 ^ i) (by omega)]
    have hm' : m = 2 ^ i + (m - 2 ^ i) := by omega
    have hbit : m.testBit i = true := by
      rw [hm', Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
      rfl
    simp only [hbit, ↓reduceIte]
    rw [eqPrefix]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hj' := Nat.testBit_two_pow_add_gt hj (m - 2 ^ i)
    rw [← hm'] at hj'
    simp only [hj']

/-- `r` doubling rounds from `u[i]` build the table after `i + r` rounds. -/
private theorem getD_doubleLayers (u : Array R) :
    ∀ (r i : ℕ) (t : Array R), 2 ^ (i + r) ≤ t.size →
      (∀ m < 2 ^ i, t.getD m 0 = eqPrefix u i m) →
      ∀ m < 2 ^ (i + r), (doubleLayers u r i (2 ^ i) t).getD m 0 = eqPrefix u (i + r) m
  | 0, i, t, _, ht, m, hm => by
    rw [doubleLayers]
    exact ht m hm
  | r + 1, i, t, hsize, ht, m, hm => by
    rw [show i + (r + 1) = (i + 1) + r by omega] at hsize hm ⊢
    rw [doubleLayers, show 2 * 2 ^ i = 2 ^ (i + 1) by rw [pow_succ]; ring]
    refine getD_doubleLayers u r (i + 1) _ ?_ ?_ m (by omega)
    · rw [size_doubleLayer]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hsize
    · exact getD_doubleLayer_eqPrefix u i t
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hsize) ht

/-- The doubling table is the Lagrange basis. -/
@[simp] theorem lagrangeBasisFast_eq_lagrangeBasis (w : Vector R n) :
    lagrangeBasisFast w = lagrangeBasis w := by
  refine Vector.ext fun k hk ↦ ?_
  have h := getD_doubleLayers w.toArray n 0 ((Array.replicate (2 ^ n) 0).set! 0 1)
    (by simp) (fun m hm ↦ by
      obtain rfl : m = 0 := by simpa using hm
      simp [eqPrefix]) k (by simpa using hk)
  rw [Nat.zero_add, pow_zero] at h
  have hb := lagrangeBasis_getElem (w := w) ⟨k, hk⟩
  rw [Fin.getElem_fin] at hb
  rw [hb]
  have hget : ∀ (a : Array R) (h : k < a.size), a[k] = a.getD k 0 := fun a h ↦ by
    simp [Array.getD_eq_getD_getElem?, h]
  simp only [lagrangeBasisFast, Vector.getElem_mk]
  rw [hget, h, eqPrefix, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp [BitVec.getLsb_eq_getElem, BitVec.getElem_ofFin]

end CMlPolynomialEval

end CompPoly
