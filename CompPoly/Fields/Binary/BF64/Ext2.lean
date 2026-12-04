/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CompPoly Contributors
-/
module

public import CompPoly.Fields.Binary.BF64.Impl
public import CompPoly.Fields.Extension
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# The degree-2 extension of `GF(2^64)`

```text
GF(2^64)[y] / (y^2 + x·y + 1),   giving GF(2^128)
```

Here `x` is the polynomial-basis element of `BF64`, the word `0x2`. An element is
`c0 + c1 * y` with each coefficient in `BF64`. The carrier comes from the computable extension
framework in `CompPoly/Fields/Extension/`. Its coefficient vector is `Vector BF64 2`, with the
limbs ordered as `c0` and `c1`. This is the field `E` of leanVM (`formal/Statement/Field.lean`
in <https://github.com/leanEthereum/leanVM>): `ext2Params` has the same degree, lower
coefficients `#v[1, x]` and base cardinality `2 ^ 64` as leanVM's `eParams`.

At degree two the framework compiles a product to Karatsuba (`Ext.mulQuad`, five `BF64`
multiplications) and the field inverse to the norm formula (`Ext.invQuad`, six `BF64`
multiplications and one `BF64` inverse). This module therefore needs no fast path of its own.

## Main definitions

* `ext2Poly` — the modulus `y^2 + x·y + 1` over `BF64`.
* `ext2Params` — its `CompPoly.Extension.ExtensionParams`.
* `Ext2` — the extension field itself.

## Main statements

* `ext2Poly_irreducible` — the quadratic is irreducible over `BF64`.
* `ext2Params_poly` — the coefficient vector `#v[1, x]` denotes that quadratic.
* `nat_card_ext2` — `Nat.card Ext2 = 2 ^ 128`.

## Implementation notes

A quadratic is irreducible exactly when it has no root. The substitution `y = x·t` turns a root
of `y^2 + x·y + 1` into a solution of `t^2 + t = x⁻²`. In characteristic two the absolute trace
`Tr(s) = ∑_{i < 64} s^(2^i)` vanishes on every `t^2 + t`, and the kernel evaluates
`Tr(x⁻²) = 1`, so no root exists. The two kernel checks use `decide +kernel` on `BF64`
multiplication. The argument and its proof follow `formal/Statement/Lemmas/FieldModulus.lean` of
leanVM.

`ext2Params_poly` ties the coefficient vector `#v[1, x]` to `y^2 + x·y + 1`. A wrong vector
would still compile and give a different ring, so
`tests/CompPolyTests/Fields/Binary/BF64/Ext2.lean` also checks reference products computed
outside Lean.
-/

@[expose] public section

namespace BF64

open Polynomial CompPoly.Extension

/-! ## The defining quadratic -/

/-- The extension modulus `y^2 + x·y + 1` over `GF(2^64)`, with `x` the word `0x2`. -/
noncomputable def ext2Poly : Polynomial BF64 := X ^ 2 + C (ofBitVec 0x2) * X + 1

/-- The quadratic has degree `2`. -/
theorem ext2Poly_natDegree : ext2Poly.natDegree = 2 := by
  rw [ext2Poly]; compute_degree!

/-- `ext2Poly_natDegree` in `degree` form. -/
theorem ext2Poly_degree : ext2Poly.degree = (2 : ℕ) := by
  rw [ext2Poly]; compute_degree!

/-- The quadratic is monic, as the extension framework requires. -/
theorem ext2Poly_monic : ext2Poly.Monic := by
  rw [ext2Poly]; monicity!

/-! ## Irreducibility

Write `s = x⁻²`. A root `a` of `y^2 + x·y + 1` gives `t = a·x⁻¹` with `t^2 + t = s`. The
absolute trace `Tr(r) = ∑_{i < 64} r^(2^i)` is additive with `Tr(r^2) = Tr(r)`, so
`Tr(t^2 + t) = t^(2^64) + t = 0`. The kernel computes `Tr(s) = 1`, a contradiction.
-/

/-- `n` terms of the trace sum `∑ t^(2^i)`, added to `acc` by repeated squaring. This is the form
the kernel evaluates. -/
def ext2TraceIter : ℕ → BF64 → BF64 → BF64
  | 0, _, acc => acc
  | n + 1, t, acc => ext2TraceIter n (t * t) (acc + t)

/-- `ext2TraceIter` computes the partial trace sum. -/
theorem ext2TraceIter_eq (n : ℕ) (t acc : BF64) :
    ext2TraceIter n t acc = acc + ∑ i ∈ Finset.range n, t ^ 2 ^ i := by
  induction n generalizing t acc with
  | zero => simp [ext2TraceIter]
  | succ n ih =>
    rw [ext2TraceIter, ih, Finset.sum_range_succ', pow_zero, pow_one, add_assoc, add_comm t]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, ← pow_mul, pow_succ, mul_comm]

/-- `x⁻¹ = x^63 + x^3 + x^2 + 1`, since `x^64 + x^4 + x^3 + x = 1` modulo the base polynomial. -/
theorem ext2_x_mul_inv :
    ofBitVec 0x2 * ofBitVec 0x800000000000000D = 1 := by
  decide +kernel

/-- The absolute trace of `x⁻²` is one. -/
theorem ext2TraceIter_inv_sq :
    ext2TraceIter 64 (ofBitVec 0x800000000000000D * ofBitVec 0x800000000000000D) 0 = 1 := by
  decide +kernel

/-- In characteristic two the trace of `t^2 + t` vanishes: the sum telescopes to
`t^(2^64) + t = 0`. -/
theorem trace_sq_add_self (t : BF64) : ∑ i ∈ Finset.range 64, (t ^ 2 + t) ^ 2 ^ i = 0 := by
  let := Fintype.ofFinite BF64
  have hadd : ∀ i : ℕ, (t ^ 2 + t) ^ 2 ^ i = t ^ 2 ^ (i + 1) + t ^ 2 ^ i := fun i => by
    rw [add_pow_char_pow, ← pow_mul, ← pow_succ']
  have tel : ∀ n : ℕ, ∑ i ∈ Finset.range n, (t ^ 2 ^ (i + 1) + t ^ 2 ^ i) = t ^ 2 ^ n + t := by
    intro n
    induction n with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      calc t ^ 2 ^ n + t + (t ^ 2 ^ (n + 1) + t ^ 2 ^ n)
          = t ^ 2 ^ (n + 1) + t + (t ^ 2 ^ n + t ^ 2 ^ n) := by ring
        _ = t ^ 2 ^ (n + 1) + t := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hq : t ^ 2 ^ 64 = t := by
    have := FiniteField.pow_card t
    rwa [card_bf64] at this
  simp only [hadd]
  rw [tel, hq, CharTwo.add_self_eq_zero]

/-- The quadratic has no root in `GF(2^64)`.

A root `a` gives `t = a·x⁻¹` with `t^2 + t = x⁻²`. The trace of the left side is zero
(`trace_sq_add_self`), and the kernel computes the trace of the right side to be one. -/
theorem ext2Poly_no_root (a : BF64) : ¬ext2Poly.IsRoot a := by
  intro h
  have ha : a ^ 2 + ofBitVec 0x2 * a + 1 = 0 := by
    simpa [ext2Poly, Polynomial.IsRoot] using h
  set gi : BF64 := ofBitVec 0x800000000000000D
  have hg : ofBitVec 0x2 * gi = 1 := ext2_x_mul_inv
  have key : (a * gi) ^ 2 + a * gi + gi * gi = 0 := by
    calc (a * gi) ^ 2 + a * gi + gi * gi
        = (a ^ 2 + ofBitVec 0x2 * a + 1) * (gi * gi) := by
          linear_combination (-(a * gi)) * hg
      _ = 0 := by rw [ha, zero_mul]
  have ht : (a * gi) ^ 2 + a * gi = gi * gi := by
    rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at key
  have h0 := trace_sq_add_self (a * gi)
  rw [ht] at h0
  have h1 := ext2TraceIter_inv_sq
  rw [ext2TraceIter_eq, zero_add] at h1
  rw [h1] at h0
  exact one_ne_zero h0

/-- The quadratic `y^2 + x·y + 1` is irreducible over `GF(2^64)`. -/
theorem ext2Poly_irreducible : Irreducible ext2Poly :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    (by rw [ext2Poly_natDegree]; decide) ext2Poly_no_root

instance : Fact (Irreducible ext2Poly) := ⟨ext2Poly_irreducible⟩

/-! ## The extension field -/

/-- Parameters of `GF(2^64)[y] / (y^2 + x·y + 1)`: degree two, with lower coefficients
`(1, x)` encoding `x·y + 1` below the leading `y^2`. -/
def ext2Params : ExtensionParams BF64 where
  d := 2
  two_le := le_rfl
  lower := #v[1, ofBitVec 0x2]
  q := 2 ^ 64

instance : Fact (Nat.card BF64 = ext2Params.q) :=
  ⟨nat_card_bf64⟩

/-- The extension has degree two. -/
@[simp] theorem ext2Params_d : ext2Params.d = 2 := rfl
/-- The base field has `2 ^ 64` elements. -/
@[simp] theorem ext2Params_q : ext2Params.q = 2 ^ 64 := rfl

/-- The parameters' defining polynomial is the quadratic. -/
theorem ext2Params_poly : ext2Params.poly = ext2Poly := by
  have h0 : ext2Params.lowerCoeff ⟨0, by norm_num⟩ = 1 := rfl
  have h1 : ext2Params.lowerCoeff ⟨1, by norm_num⟩ = ofBitVec 0x2 := rfl
  rw [ExtensionParams.poly, ext2Poly]
  show X ^ 2 + (∑ i : Fin 2, C (ext2Params.lowerCoeff i) * X ^ (i : ℕ)) =
    X ^ 2 + C (ofBitVec 0x2) * X + 1
  rw [Fin.sum_univ_two, show ext2Params.lowerCoeff (0 : Fin 2) = 1 from h0,
    show ext2Params.lowerCoeff (1 : Fin 2) = ofBitVec 0x2 from h1]
  simp only [map_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  ring

instance : Fact (Irreducible ext2Params.poly) :=
  ⟨ext2Params_poly ▸ ext2Poly_irreducible⟩

/-- `GF(2^128)`, the degree-two extension `GF(2^64)[y] / (y^2 + x·y + 1)`.

Its coefficient vector has two limbs representing `c0 + c1 * y` in that order. -/
abbrev Ext2 : Type := Ext ext2Params

/-- The extension inherits characteristic two from its base field. -/
instance : CharP Ext2 2 :=
  charP_of_injective_algebraMap' (R := BF64) (A := Ext2) 2

/-- The adjoined root `y` of `y^2 + x·y + 1`, as an element of `Ext2`. -/
def ext2Gen : Ext2 := Ext.gen

/--
`ext2Gen` is the framework's `Ext.gen`.

Deliberately **not** `@[simp]`: as a rewrite it fires before `ext2Gen_sq` can match, which
would knock that lemma out of the simp set.
-/
theorem ext2Gen_eq_gen : ext2Gen = Ext.gen := rfl

/-- `ext2Gen` maps to the adjoined root of the specification. -/
@[simp] theorem toQuot_ext2Gen : Ext.toQuot ext2Gen = Ext.rt ext2Params := Ext.toQuot_gen

/-- `ext2Gen` is a root of `y^2 + x·y + 1`, in the form `aeval` expects. -/
theorem aeval_ext2Gen : aeval ext2Gen ext2Params.poly = 0 := Ext.aeval_gen_poly

/-- **The defining relation**: the adjoined root satisfies `y^2 = x·y + 1`. -/
@[simp] theorem ext2Gen_sq : ext2Gen ^ 2 = Ext.ofBase (ofBitVec 0x2) * ext2Gen + 1 := by
  have h := aeval_ext2Gen
  rw [ext2Params_poly, ext2Poly] at h
  simp only [map_add, map_pow, map_mul, aeval_X, aeval_C, aeval_one,
    Ext.algebraMap_eq_ofBase] at h
  rw [← sub_eq_zero, CharTwo.sub_eq_add, ← h, add_assoc]

/-- `Ext2` has `2 ^ 128` elements, independently of an enumeration. -/
@[simp] theorem nat_card_ext2 : Nat.card Ext2 = 2 ^ 128 := by
  rw [Ext.nat_card_ext, ext2Params_q, ext2Params_d, ← pow_mul]

-- Stated for any enumeration, since `Ext2` has no global `Fintype` instance.
set_option linter.concreteInstances false in
/-- Any enumeration of `Ext2` has `2 ^ 128` elements. -/
@[simp] theorem card_ext2 [Fintype Ext2] : Fintype.card Ext2 = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card, nat_card_ext2]

end BF64
