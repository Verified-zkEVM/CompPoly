/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Multilinear.Basic

/-!
# Restricting a multilinear evaluation table

Fixing one coordinate of a multilinear extension halves the size of its evaluation table.
In little-endian order, `bindTop` interpolates between the two halves of the table, and
`bindBot` interpolates between adjacent entries.

`restrictTop` and `restrictBot` repeat these operations in challenge order. For example,
given challenges `#v[a, b]` and a remaining point `#v[x]`, the original evaluation point
is `#v[x, b, a]` for top restriction and `#v[a, b, x]` for bottom restriction.
`evalMle_restrictTop` and `evalMle_restrictBot` prove these identities for any number of
challenges and remaining coordinates.
-/

@[expose] public section

namespace CompPoly.CMlPolynomialEval

variable {R : Type*}

/-- View a table at an equal number of variables without changing its entries. -/
def cast {n n' : ℕ} (h : n = n') (t : CMlPolynomialEval R n) : CMlPolynomialEval R n' :=
  Vector.cast (congrArg (2 ^ ·) h) t

section Top

variable [One R] [Sub R] [Mul R] [Add R]

/-- Set the highest coordinate to `r` by interpolating entries that differ in the highest bit. -/
def bindTop {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) : CMlPolynomialEval R n :=
  Vector.ofFn fun i : Fin (2 ^ n) =>
    (1 - r) * t[i.val]'(by omega) + r * t[i.val + 2 ^ n]'(by omega)

/-- Set the highest `j` coordinates, starting with `c[0]` at the highest coordinate. -/
def restrictTop : {k : ℕ} → (j : ℕ) → CMlPolynomialEval R (k + j) → Vector R j →
    CMlPolynomialEval R k
  | _, 0, t, _ => t
  | _, j + 1, t, c => restrictTop j (bindTop t c.head) c.tail

/-- Entry `i` interpolates between the entries at offset `i` in each half of the table. -/
theorem bindTop_get {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (i : ℕ)
    (hi : i < 2 ^ n) :
    (bindTop t r)[i] = (1 - r) * t[i]'(by omega) + r * t[i + 2 ^ n]'(by omega) := by
  simp only [bindTop, Vector.getElem_ofFn]

end Top

/-- Split the list of challenges at the first coordinate. -/
private theorem challenges_toList {j : ℕ} (c : Vector R (j + 1)) :
    c.toList = c.head :: c.tail.toList := by
  have h : c.toList ≠ [] := by simp
  simpa only [List.head_eq_getElem, Vector.getElem_toList, Vector.head, Vector.toList_tail]
    using (List.cons_head_tail h).symm

variable [CommRing R]

/-- Set the lowest coordinate to `r` using the first interpolation layer of `evalMle`. -/
abbrev bindBot {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) : CMlPolynomialEval R n :=
  evalMleLayer t r

/-- Set the lowest `j` coordinates, starting with `c[0]` at the lowest coordinate. -/
def restrictBot : {k : ℕ} → (j : ℕ) → CMlPolynomialEval R (k + j) → Vector R j →
    CMlPolynomialEval R k
  | _, 0, t, _ => t
  | _, j + 1, t, c => restrictBot j (bindBot t c.head) c.tail

/-- Entry `i` interpolates between the adjacent entries at `2 * i` and `2 * i + 1`. -/
theorem bindBot_get {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (i : ℕ)
    (hi : i < 2 ^ n) :
    (bindBot t r)[i] = (1 - r) * t[2 * i]'(by omega) + r * t[2 * i + 1]'(by omega) :=
  evalMleLayer_get t r ⟨i, hi⟩

/-- Fixing the highest and lowest coordinates gives the same table in either order. -/
theorem bindBot_bindTop {n : ℕ} (t : CMlPolynomialEval R (n + 1 + 1)) (r s : R) :
    bindBot (bindTop t r) s = bindTop (bindBot t s) r := by
  ext i hi
  simp only [bindBot_get, bindTop_get]
  have he : 2 * (i + 2 ^ n) = 2 * i + 2 ^ (n + 1) := by omega
  simp only [he, Nat.add_right_comm (2 * i) (2 ^ (n + 1)) 1]
  ring

/-- Evaluating after fixing the highest coordinate appends `r` to the evaluation point. -/
theorem evalMle_bindTop {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (z : Vector R n) :
    evalMle (bindTop t r) z = evalMle t (z.push r) := by
  induction n with
  | zero =>
    rw [evalMle_zero, evalMle_succ, evalMle_zero]
    have h : (z.push r).head = r := Vector.getElem_push_eq
    rw [h]
    rfl
  | succ n ih =>
    have hh : (z.push r).head = z.head := Vector.getElem_push_lt (by omega)
    have ht : (z.push r).tail = z.tail.push r := by
      apply Vector.toList_inj.mp
      rw [Vector.toList_tail, Vector.toList_push, List.tail_append_of_ne_nil (by simp),
        Vector.toList_push, Vector.toList_tail]
    change evalMle (bindBot (bindTop t r) z.head) z.tail = _
    rw [bindBot_bindTop, ih, evalMle_succ t, hh, ht]

/-- Evaluating after fixing the lowest coordinate prepends `r` to the evaluation point. -/
theorem evalMle_bindBot {n : ℕ} (t : CMlPolynomialEval R (n + 1)) (r : R) (z : Vector R n) :
    evalMle (bindBot t r) z = evalMle t (Vector.pushFront r z) := by
  rw [evalMle_succ t, Vector.head_pushFront, Vector.tail_pushFront]

/-- Top restriction appends the challenges to the evaluation point in reverse order. -/
theorem evalMle_restrictTop {k : ℕ} (j : ℕ) (t : CMlPolynomialEval R (k + j)) (c : Vector R j)
    (z : Vector R k) :
    evalMle (restrictTop j t c) z = evalMle t (z ++ c.reverse) := by
  induction j with
  | zero =>
    rw [restrictTop]
    congr 1
    exact Vector.ext fun i hi => (Vector.getElem_append_left hi).symm
  | succ j ih =>
    rw [restrictTop, ih, evalMle_bindTop]
    congr 1
    apply Vector.toList_inj.mp
    rw [Vector.toList_push, Vector.toList_append, Vector.toList_append,
      Vector.toList_reverse, Vector.toList_reverse, challenges_toList c,
      List.reverse_cons, List.append_assoc]

/-- Bottom restriction prepends the challenges to the evaluation point in their given order. -/
theorem evalMle_restrictBot {k : ℕ} (j : ℕ) (t : CMlPolynomialEval R (k + j)) (c : Vector R j)
    (z : Vector R k) :
    evalMle (restrictBot j t c) z = evalMle t (Vector.cast (Nat.add_comm j k) (c ++ z)) := by
  induction j with
  | zero =>
    rw [restrictBot]
    congr 1
    ext i hi
    simp
  | succ j ih =>
    rw [restrictBot, ih, evalMle_bindBot]
    congr 1
    apply Vector.toList_inj.mp
    rw [Vector.cons_toList_eq_List_cons, Vector.toList_cast, Vector.toList_cast,
      Vector.toList_append, Vector.toList_append, challenges_toList c, List.cons_append]

end CompPoly.CMlPolynomialEval
