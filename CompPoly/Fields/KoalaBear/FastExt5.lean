/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregor Mitscha-Baude
-/
module

public import CompPoly.Fields.Extension.Bytes
public import CompPoly.Fields.Extension.Map
public import CompPoly.Fields.KoalaBear.Ext5
public import CompPoly.Fields.KoalaBear.Fast
public import CompPoly.Fields.Montgomery.Native32Bytes
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The degree-5 extension of KoalaBear over the fast carrier

`KoalaBear.Fast.Ext5` is `KoalaBear[X] / (X^5 + X^2 - 1)` with five Montgomery coefficients, the
same field as Plonky3's `QuinticTrinomialExtensionField<KoalaBear>`.

* Multiplication reduces the schoolbook product by `X^5 = 1 - X^2`. The reduction is folded into
  the right factors, so every output coefficient is a sum of five products: four go through
  `mulAdd4` with a single Montgomery reduction, the fifth is one more product.
* Inversion computes the first column of the adjugate of the multiplication matrix by Laplace
  expansion over 19 shared 2×2 minors (`adj`). It then extracts the norm as the constant term of
  `a * adj a` and scales by one base-field inverse (`inv`).

The spec field `Ext5.Spec` is the framework's `Ext` over the fast base field itself
(`Ext5.params`). Its irreducibility certificate is `KoalaBear.quinticPoly_irreducible` for the spec
`KoalaBear.Ext5` over `KoalaBear.Field`, transferred along `ringEquiv` (`params_eq_map`).
`toSpec` maps into the spec field, and `toSpec_add`, `toSpec_mul`, `toSpec_inv`, … show that every
operation agrees with it; `specEquiv` packages it as a ring isomorphism. The byte encoding is the
five coefficient encodings in ascending order, as for the spec field and Plonky3
(`toBytes_toSpec`).
-/

@[expose] public section

namespace KoalaBear.Fast

open CompPoly CompPoly.Extension Montgomery.Native32 Polynomial

/-- `c0 + c1 X + c2 X^2 + c3 X^3 + c4 X^4` in `KoalaBear[X] / (X^5 + X^2 - 1)`, with fast
coefficients. -/
structure Ext5 where
  c0 : Field
  c1 : Field
  c2 : Field
  c3 : Field
  c4 : Field
deriving DecidableEq

namespace Ext5

instance : Zero Ext5 := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One Ext5 := ⟨⟨1, 0, 0, 0, 0⟩⟩
instance : Inhabited Ext5 := ⟨0⟩
instance : Add Ext5 :=
  ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩⟩
instance : Neg Ext5 := ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩⟩
instance : Sub Ext5 :=
  ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩⟩

/-- A base-field element. -/
@[inline] def ofBase (x : Field) : Ext5 := ⟨x, 0, 0, 0, 0⟩

/-- Multiplication by a base-field element. -/
@[inline] def smul (x : Field) (a : Ext5) : Ext5 :=
  ⟨x * a.c0, x * a.c1, x * a.c2, x * a.c3, x * a.c4⟩

/-- Product modulo `X^5 + X^2 - 1`. With `X^5 = 1 - X^2`, `X^6 = X - X^3`, `X^7 = X^2 - X^4` and
`X^8 = X^3 + X^2 - 1`, the reduction is folded into the differences `u`, `v`, `w`, `z` of the
right factor's coefficients. -/
@[inline] def mul (a b : Ext5) : Ext5 :=
  let u := b.c1 - b.c4
  let v := b.c0 - b.c3
  let w := b.c4 - b.c2
  let z := b.c3 - u
  ⟨mulAdd4 a.c0 b.c0 a.c1 b.c4 a.c2 b.c3 a.c3 b.c2 + a.c4 * u,
    mulAdd4 a.c0 b.c1 a.c1 b.c0 a.c2 b.c4 a.c3 b.c3 + a.c4 * b.c2,
    mulAdd4 a.c0 b.c2 a.c1 u a.c2 v a.c3 w + a.c4 * z,
    mulAdd4 a.c0 b.c3 a.c1 b.c2 a.c2 u a.c3 v + a.c4 * w,
    mulAdd4 a.c0 b.c4 a.c1 b.c3 a.c2 b.c2 a.c3 u + a.c4 * v⟩

instance : Mul Ext5 := ⟨mul⟩

/-- Exponentiation by repeated squaring. -/
@[specialize] def pow (a : Ext5) (n : ℕ) : Ext5 := npowBinRec n a

/-- First column of the adjugate of the multiplication matrix of `a` modulo `X^5 + X^2 - 1`.
Computed by Laplace expansion across rows `(1, 2)` and `(3, 4)` using 19 shared 2×2 minors. -/
@[inline] def adj (a : Ext5) : Ext5 :=
  let a0 := a.c0; let a1 := a.c1; let a2 := a.c2; let a3 := a.c3; let a4 := a.c4
  let u := a1 - a4
  let v := a0 - a3
  let w := a4 - a2
  let z := a3 - u
  -- 2×2 minors of rows 1 and 2: [a1, a0, a4, a3, a2] and [a2, u, v, w, z]
  let t01 := mulSub2 a1 u a0 a2
  let t02 := mulSub2 a1 v a4 a2
  let t03 := mulSub2 a1 w a3 a2
  let t04 := mulSub2 a1 z a2 a2
  let t12 := mulSub2 a0 v a4 u
  let t13 := mulSub2 a0 w a3 u
  let t14 := mulSub2 a0 z a2 u
  let t23 := mulSub2 a4 w a3 v
  let t24 := mulSub2 a4 z a2 v
  let t34 := mulSub2 a3 z a2 w
  -- 2×2 minors of rows 3 and 4: [a3, a2, u, v, w] and [a4, a3, a2, u, v] (b04 = -t23)
  let b01 := mulSub2 a3 a3 a2 a4
  let b02 := mulSub2 a3 a2 u a4
  let b03 := mulSub2 a3 u v a4
  let b04 := -t23
  let b12 := mulSub2 a2 a2 u a3
  let b13 := mulSub2 a2 u v a3
  let b14 := mulSub2 a2 v w a3
  let b23 := mulSub2 u u v a2
  let b24 := mulSub2 u v w a2
  let b34 := mulSub2 v v w u
  ⟨mulAdd4Sub2 t12 b34 t14 b23 t23 b14 t34 b12 t13 b24 t24 b13,
    -(mulAdd4Sub2 t02 b34 t04 b23 t23 b04 t34 b02 t03 b24 t24 b03),
    mulAdd4Sub2 t01 b34 t04 b13 t13 b04 t34 b01 t03 b14 t14 b03,
    -(mulAdd4Sub2 t01 b24 t04 b12 t12 b04 t24 b01 t02 b14 t14 b02),
    mulAdd4Sub2 t01 b23 t03 b12 t12 b03 t23 b01 t02 b13 t13 b02⟩

/-- The norm of `a` to the base field: the constant term of `a * adj a`, equal to the
determinant of the multiplication matrix of `a`. -/
@[inline] def norm (a : Ext5) : Field :=
  let ⟨c0, c1, c2, c3, c4⟩ := adj a
  mulAdd4 a.c0 c0 a.c4 c1 a.c3 c2 a.c2 c3 + (a.c1 - a.c4) * c4

/-- Inverse through the adjugate and norm to the base field: `a * adj a = ofBase (norm a)`, so
`a⁻¹ = smul (norm a)⁻¹ (adj a)`. Zero maps to zero. -/
@[inline] def inv (a : Ext5) : Ext5 :=
  let ⟨c0, c1, c2, c3, c4⟩ := adj a
  let n := mulAdd4 a.c0 c0 a.c4 c1 a.c3 c2 a.c2 c3 + (a.c1 - a.c4) * c4
  let ni := n⁻¹
  ⟨ni * c0, ni * c1, ni * c2, ni * c3, ni * c4⟩

instance : Inv Ext5 := ⟨inv⟩

theorem inv_def (a : Ext5) : a⁻¹ = inv a := rfl
instance : Div Ext5 := ⟨fun a b ↦ a * b⁻¹⟩

/-- The spec field's parameters: `X^5 + X^2 - 1` over the fast carrier, the lower coefficients
`(-1, 0, 1, 0, 0)`. -/
def params : ExtensionParams Field where
  d := 5
  two_le := by norm_num
  lower := #v[-1, 0, 1, 0, 0]
  q := fieldSize

/-- The spec field's parameters are those of `KoalaBear.Ext5`, mapped to the fast carrier. -/
theorem params_eq_map : params = ext5Params.map (ringEquiv.symm : KoalaBear.Field →+* Field) := by
  unfold params ExtensionParams.map ext5Params
  congr 1
  refine Vector.ext fun i hi ↦ ?_
  simp only [Vector.getElem_map]
  have hi : i < 5 := hi
  interval_cases i <;> simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, map_neg, map_one, map_zero]

instance : Fact (Nat.card Field = params.q) := ⟨natCard_fastField⟩

instance : Fact (Irreducible params.poly) :=
  ⟨params_eq_map ▸
    ExtensionParams.irreducible_map_poly _ _ (Fact.out (p := Irreducible ext5Params.poly))⟩

/-- The spec field `Field[X] / (X^5 + X^2 - 1)`. -/
abbrev Spec : Type := Ext params

@[simp] theorem card_spec : Fintype.card Spec = fieldSize ^ 5 := Ext.card_ext

/-- The spec field's parameters. -/
abbrev P : ExtensionParams Field := params

/-- The `k`-th coordinate, or zero past the degree. -/
def coord (a : Ext5) : ℕ → Field
  | 0 => a.c0
  | 1 => a.c1
  | 2 => a.c2
  | 3 => a.c3
  | 4 => a.c4
  | _ => 0

/-- The same element of the spec field. -/
def toSpec (a : Ext5) : Spec := Ext.ofFn (P := P) fun i ↦ coord a i

/-- The fast element with the spec field element's coordinates. -/
def ofSpec (x : Spec) : Ext5 :=
  ⟨Ext.coeffNat x 0, Ext.coeffNat x 1, Ext.coeffNat x 2, Ext.coeffNat x 3, Ext.coeffNat x 4⟩

theorem d_eq : P.d = 5 := rfl

theorem coeffNat_toSpec (a : Ext5) {k : ℕ} (hk : k < 5) :
    Ext.coeffNat (toSpec a) k = coord a k := by
  rw [Ext.coeffNat_of_lt _ (by rw [d_eq]; exact hk)]
  simp only [toSpec, Ext.coeff_ofFn]

/-- Two spec elements agree when their first five coordinates do. -/
theorem spec_ext {x y : Spec} (h : ∀ k < 5, Ext.coeffNat x k = Ext.coeffNat y k) :
    x = y := by
  ext ⟨k, hk⟩
  have := h k hk
  rwa [Ext.coeffNat_of_lt _ hk, Ext.coeffNat_of_lt _ hk] at this

theorem ext' {a b : Ext5} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) : a = b := by
  cases a; cases b; simp_all

theorem toSpec_ofSpec (x : Spec) : toSpec (ofSpec x) = x := by
  apply spec_ext
  intro k hk
  rw [coeffNat_toSpec _ hk]
  interval_cases k <;> rfl

theorem ofSpec_toSpec (a : Ext5) : ofSpec (toSpec a) = a := by
  apply ext'
  · rw [ofSpec, coeffNat_toSpec a (by decide : 0 < 5)]; rfl
  · rw [ofSpec, coeffNat_toSpec a (by decide : 1 < 5)]; rfl
  · rw [ofSpec, coeffNat_toSpec a (by decide : 2 < 5)]; rfl
  · rw [ofSpec, coeffNat_toSpec a (by decide : 3 < 5)]; rfl
  · rw [ofSpec, coeffNat_toSpec a (by decide : 4 < 5)]; rfl

theorem toSpec_injective : Function.Injective toSpec :=
  Function.LeftInverse.injective ofSpec_toSpec

/-- The coordinates' image in the quotient. -/
local notation "ι" => algebraMap Field (AdjoinRoot P.poly)

/-- The coordinates of `toSpec a` in the adjoined-root quotient. -/
theorem toQuot_toSpec (a : Ext5) :
    Ext.toQuot (toSpec a) =
      ι a.c0 + ι a.c1 * Ext.rt P + ι a.c2 * Ext.rt P ^ 2 + ι a.c3 * Ext.rt P ^ 3 +
        ι a.c4 * Ext.rt P ^ 4 := by
  rw [Ext.toQuot_rangeForm, d_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
  rw [coeffNat_toSpec a (by decide : 0 < 5), coeffNat_toSpec a (by decide : 1 < 5),
    coeffNat_toSpec a (by decide : 2 < 5), coeffNat_toSpec a (by decide : 3 < 5),
    coeffNat_toSpec a (by decide : 4 < 5)]
  rfl

/-- The defining relation of the root in the quotient. -/
theorem rt_pow_five : Ext.rt P ^ 5 = 1 - Ext.rt P ^ 2 := by
  have h : Ext.rt P ^ 5 + ∑ i : Fin 5, ι (P.lowerCoeff i) * Ext.rt P ^ (i : ℕ) = 0 :=
    Ext.rt_relation
  rw [Fin.sum_univ_five,
    show P.lowerCoeff (0 : Fin 5) = -1 from rfl, show P.lowerCoeff (1 : Fin 5) = 0 from rfl,
    show P.lowerCoeff (2 : Fin 5) = 1 from rfl, show P.lowerCoeff (3 : Fin 5) = 0 from rfl,
    show P.lowerCoeff (4 : Fin 5) = 0 from rfl] at h
  simp only [map_neg, map_one, map_zero, Fin.val_zero, Fin.val_two, pow_zero] at h
  linear_combination h

@[simp] theorem toSpec_zero : toSpec 0 = 0 := by
  apply spec_ext; intro k hk
  have hk' : k < P.d := by rw [d_eq]; exact hk
  rw [coeffNat_toSpec _ hk, Ext.coeffNat_of_lt _ hk', Ext.coeff_zero]
  interval_cases k <;> rfl

@[simp] theorem toSpec_one : toSpec 1 = 1 := by
  apply spec_ext; intro k hk
  have hk' : k < P.d := by rw [d_eq]; exact hk
  rw [coeffNat_toSpec _ hk, Ext.coeffNat_of_lt _ hk', Ext.coeff_one]
  interval_cases k <;> rfl

@[simp] theorem toSpec_add (a b : Ext5) : toSpec (a + b) = toSpec a + toSpec b := by
  apply spec_ext; intro k hk
  have hk' : k < P.d := by rw [d_eq]; exact hk
  rw [coeffNat_toSpec _ hk, Ext.coeffNat_of_lt _ hk', Ext.coeff_add,
    ← Ext.coeffNat_of_lt _ hk', ← Ext.coeffNat_of_lt _ hk',
    coeffNat_toSpec _ hk, coeffNat_toSpec _ hk]
  interval_cases k <;> rfl

@[simp] theorem toSpec_neg (a : Ext5) : toSpec (-a) = -toSpec a := by
  apply spec_ext; intro k hk
  have hk' : k < P.d := by rw [d_eq]; exact hk
  rw [coeffNat_toSpec _ hk, Ext.coeffNat_of_lt _ hk', Ext.coeff_neg,
    ← Ext.coeffNat_of_lt _ hk', coeffNat_toSpec _ hk]
  interval_cases k <;> rfl

@[simp] theorem toSpec_sub (a b : Ext5) : toSpec (a - b) = toSpec a - toSpec b := by
  apply spec_ext; intro k hk
  have hk' : k < P.d := by rw [d_eq]; exact hk
  rw [coeffNat_toSpec _ hk, Ext.coeffNat_of_lt _ hk', Ext.coeff_sub,
    ← Ext.coeffNat_of_lt _ hk', ← Ext.coeffNat_of_lt _ hk',
    coeffNat_toSpec _ hk, coeffNat_toSpec _ hk]
  interval_cases k <;> rfl

@[simp] theorem toSpec_mul (a b : Ext5) : toSpec (a * b) = toSpec a * toSpec b := by
  apply Ext.toQuot_injective
  rw [Ext.toQuot_mul, toQuot_toSpec, toQuot_toSpec, toQuot_toSpec]
  simp only [show a * b = mul a b from rfl, mul, mulAdd4_eq, map_add, map_sub, map_mul]
  set a0 := ι a.c0
  set a1 := ι a.c1
  set a2 := ι a.c2
  set a3 := ι a.c3
  set a4 := ι a.c4
  set b0 := ι b.c0
  set b1 := ι b.c1
  set b2 := ι b.c2
  set b3 := ι b.c3
  set b4 := ι b.c4
  set r := Ext.rt P
  linear_combination -((a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) + (a2 * b4 + a3 * b3 + a4 * b2) * r +
    (a3 * b4 + a4 * b3) * r ^ 2 + a4 * b4 * (r ^ 3 - 1)) * rt_pow_five

/-! ### Inversion -/

/-- `toSpec` turns fast powers into spec powers. -/
@[simp] theorem toSpec_pow (a : Ext5) (n : ℕ) : toSpec (pow a n) = toSpec a ^ n := by
  let : Semigroup Ext5 :=
    { mul_assoc x y z := toSpec_injective (by simp only [toSpec_mul, _root_.mul_assoc]) }
  induction n with
  | zero => rw [pow, npowBinRec_zero, toSpec_one, _root_.pow_zero]
  | succ n ih => rw [pow, npowBinRec_succ, ← pow, toSpec_mul, ih, _root_.pow_succ]

/-- The 5×5 matrix of multiplication by `a` in the power basis `1, X, X^2, X^3, X^4`. -/
private def mulMatrix (a : Ext5) : Matrix (Fin 5) (Fin 5) Field :=
  let u := a.c1 - a.c4
  let v := a.c0 - a.c3
  let w := a.c4 - a.c2
  let z := a.c3 - u
  fun i j ↦ match i, j with
  | 0, 0 => a.c0 | 0, 1 => a.c4 | 0, 2 => a.c3 | 0, 3 => a.c2 | 0, 4 => u
  | 1, 0 => a.c1 | 1, 1 => a.c0 | 1, 2 => a.c4 | 1, 3 => a.c3 | 1, 4 => a.c2
  | 2, 0 => a.c2 | 2, 1 => u    | 2, 2 => v    | 2, 3 => w    | 2, 4 => z
  | 3, 0 => a.c3 | 3, 1 => a.c2 | 3, 2 => u    | 3, 3 => v    | 3, 4 => w
  | 4, 0 => a.c4 | 4, 1 => a.c3 | 4, 2 => a.c2 | 4, 3 => u    | 4, 4 => v

private def coordVec (a : Ext5) : Fin 5 → Field
  | 0 => a.c0 | 1 => a.c1 | 2 => a.c2 | 3 => a.c3 | 4 => a.c4

private theorem coordVec_0 (x : Ext5) : coordVec x 0 = x.c0 := rfl
private theorem coordVec_1 (x : Ext5) : coordVec x 1 = x.c1 := rfl
private theorem coordVec_2 (x : Ext5) : coordVec x 2 = x.c2 := rfl
private theorem coordVec_3 (x : Ext5) : coordVec x 3 = x.c3 := rfl
private theorem coordVec_4 (x : Ext5) : coordVec x 4 = x.c4 := rfl

private theorem coordVec_mul_eq_mulVec (a b : Ext5) (i : Fin 5) :
    coordVec (a * b) i = (mulMatrix a).mulVec (coordVec b) i := by
  fin_cases i <;>
    simp only [coordVec, mulMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      show a * b = mul a b from rfl, mul, mulAdd4_eq] <;>
    ring

private def basisElem : Fin 5 → Ext5
  | 0 => ⟨1, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1⟩

private theorem coordVec_basisElem (j i : Fin 5) :
    coordVec (basisElem j) i = (1 : Matrix (Fin 5) (Fin 5) Field) i j := by
  fin_cases j <;> fin_cases i <;> rfl

private theorem mulMatrix_apply_eq_coordVec (a : Ext5) (i j : Fin 5) :
    mulMatrix a i j = coordVec (a * basisElem j) i := by
  rw [coordVec_mul_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct, coordVec_basisElem, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem mulMatrix_mul (a b : Ext5) : mulMatrix (a * b) = mulMatrix a * mulMatrix b := by
  ext i j
  rw [Matrix.mul_apply, mulMatrix_apply_eq_coordVec,
    show (a * b) * basisElem j = a * (b * basisElem j) from
      toSpec_injective (by simp only [toSpec_mul, _root_.mul_assoc]),
    coordVec_mul_eq_mulVec, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mulMatrix_apply_eq_coordVec, mulMatrix_apply_eq_coordVec]

private theorem mulMatrix_one : mulMatrix 1 = 1 := by
  ext i j
  rw [mulMatrix_apply_eq_coordVec, show (1 : Ext5) * basisElem j = basisElem j from
    toSpec_injective (by simp only [toSpec_mul, toSpec_one, one_mul])]
  exact coordVec_basisElem j i

private theorem det_fin4 (M : Matrix (Fin 4) (Fin 4) Field) :
    M.det =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 2 2 * M 3 3 - M 2 3 * M 3 2)
      - (M 0 0 * M 1 2 - M 0 2 * M 1 0) * (M 2 1 * M 3 3 - M 2 3 * M 3 1)
      + (M 0 0 * M 1 3 - M 0 3 * M 1 0) * (M 2 1 * M 3 2 - M 2 2 * M 3 1)
      + (M 0 1 * M 1 2 - M 0 2 * M 1 1) * (M 2 0 * M 3 3 - M 2 3 * M 3 0)
      - (M 0 1 * M 1 3 - M 0 3 * M 1 1) * (M 2 0 * M 3 2 - M 2 2 * M 3 0)
      + (M 0 2 * M 1 3 - M 0 3 * M 1 2) * (M 2 0 * M 3 1 - M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.isValue]
  have hs : ∀ (k : Fin 3), k.succ = ⟨k.val + 1, by omega⟩ := fun _ ↦ rfl
  have hc : ∀ (k : Fin 3), k.castSucc = ⟨k.val, by omega⟩ := fun _ ↦ rfl
  simp only [hs, Fin.succAbove, hc, Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
  norm_num only
  simp only [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, show (⟨1, by omega⟩ : Fin 4) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, show (⟨3, by omega⟩ : Fin 4) = 3 from rfl,
    ↓reduceIte]
  ring

private theorem adjugate_col_zero (M : Matrix (Fin 5) (Fin 5) Field) (i : Fin 5) :
    M.adjugate i 0 = (-1) ^ (i : ℕ) * (M.submatrix Fin.succ i.succAbove).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single i]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]; congr 1
  · intro j _ hji; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hji]
  · simp

private theorem laplace_pos (p1 p2 p3 p4 p5 p6 : Field) :
    p1 + p3 + p4 + p6 - p2 - p5 = p1 - p2 + p3 + p4 - p5 + p6 := by ring

private theorem laplace_neg (p1 p2 p3 p4 p5 p6 : Field) :
    -(p1 + p3 + p4 + p6 - p2 - p5) = (-1) * (p1 - p2 + p3 + p4 - p5 + p6) := by ring

private theorem coordVec_adj_eq_adjugate (a : Ext5) (i : Fin 5) :
    coordVec (adj a) i = (mulMatrix a).adjugate i 0 := by
  rw [adjugate_col_zero, det_fin4]
  have hb04 : -(a.c4 * (a.c4 - a.c2) - a.c3 * (a.c0 - a.c3)) =
      a.c3 * (a.c0 - a.c3) - (a.c4 - a.c2) * a.c4 := by ring
  have hs : ∀ (k : Fin 4), k.succ = ⟨k.val + 1, by omega⟩ := fun _ ↦ rfl
  have hc : ∀ (k : Fin 4), k.castSucc = ⟨k.val, by omega⟩ := fun _ ↦ rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 =>
    first | rw [coordVec_0] | rw [coordVec_1] | rw [coordVec_2]
          | rw [coordVec_3] | rw [coordVec_4]
    simp only [Matrix.submatrix_apply, hs, Fin.succAbove, hc, Fin.lt_def, Fin.isValue,
      Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, show (3 : Fin 5).val = 3 from rfl,
      show (4 : Fin 5).val = 4 from rfl]
    norm_num only
    simp only [show (⟨0, by omega⟩ : Fin 5) = 0 from rfl,
      show (⟨1, by omega⟩ : Fin 5) = 1 from rfl, show (⟨2, by omega⟩ : Fin 5) = 2 from rfl,
      show (⟨3, by omega⟩ : Fin 5) = 3 from rfl, show (⟨4, by omega⟩ : Fin 5) = 4 from rfl,
      ↓reduceIte, one_mul]
    dsimp only [adj, mulMatrix]
    simp only [mulAdd4Sub2_eq, mulSub2_eq, hb04]
    first | exact laplace_pos .. | exact laplace_neg ..

private theorem coordVec_mul_adj (a : Ext5) (i : Fin 5) :
    coordVec (a * adj a) i = coordVec (ofBase (mulMatrix a).det) i := by
  have hi := congrFun (congrFun (Matrix.mul_adjugate (mulMatrix a)) i) 0
  rw [coordVec_mul_eq_mulVec, Matrix.mulVec, dotProduct]
  have hsum : (∑ j : Fin 5, mulMatrix a i j * coordVec (adj a) j) =
      (mulMatrix a * (mulMatrix a).adjugate) i 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordVec_adj_eq_adjugate]
  rw [hsum, hi, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  fin_cases i <;> simp [coordVec, ofBase]

private theorem mul_adj (a : Ext5) : a * adj a = ofBase (mulMatrix a).det :=
  ext' (coordVec_mul_adj a 0) (coordVec_mul_adj a 1) (coordVec_mul_adj a 2)
    (coordVec_mul_adj a 3) (coordVec_mul_adj a 4)

private theorem norm_eq_det (a : Ext5) : norm a = (mulMatrix a).det := by
  have h := congrArg Ext5.c0 (mul_adj a)
  rw [show (ofBase (mulMatrix a).det).c0 = (mulMatrix a).det from rfl] at h
  rw [← h]
  simp only [show a * adj a = mul a (adj a) from rfl, mul, norm, mulAdd4_eq]
  ring

@[simp] theorem toSpec_ofBase (x : Field) : toSpec (ofBase x) = Ext.ofBase x := by
  apply spec_ext; intro k hk
  have hk' : k < P.d := by rw [d_eq]; exact hk
  rw [coeffNat_toSpec _ hk, Ext.coeffNat_of_lt _ hk', Ext.coeff_ofBase]
  interval_cases k <;> rfl

@[simp] theorem toSpec_smul (x : Field) (a : Ext5) : toSpec (smul x a) = x • toSpec a := by
  apply spec_ext; intro k hk
  have hk' : k < P.d := by rw [d_eq]; exact hk
  rw [coeffNat_toSpec _ hk, Ext.coeffNat_of_lt _ hk', Ext.coeff_smul,
    ← Ext.coeffNat_of_lt _ hk', coeffNat_toSpec _ hk]
  interval_cases k <;> rfl

private theorem inv_zero_fast : (0 : Ext5)⁻¹ = 0 := by
  have h0 : (0 : Ext5) = ⟨0, 0, 0, 0, 0⟩ := rfl
  have hadj : adj 0 = 0 := by
    rw [h0]
    apply ext' <;>
      simp only [adj, mulSub2_eq, mulAdd4Sub2_eq, sub_self, mul_zero, add_zero, neg_zero]
  rw [inv_def, inv, hadj, h0]
  apply ext' <;> simp only [mul_zero]

theorem toSpec_inv (a : Ext5) : toSpec a⁻¹ = (toSpec a)⁻¹ := by
  by_cases ha : toSpec a = 0
  · have ha0 : a = 0 := toSpec_injective (ha.trans toSpec_zero.symm)
    subst ha0
    rw [inv_zero_fast, toSpec_zero, inv_zero]
  · have hinv : a * ofSpec (toSpec a)⁻¹ = 1 :=
      toSpec_injective (by rw [toSpec_mul, toSpec_ofSpec, mul_inv_cancel₀ ha, toSpec_one])
    have hdet : (mulMatrix a).det ≠ 0 := by
      intro h0
      have hm := congrArg Matrix.det (mulMatrix_mul a (ofSpec (toSpec a)⁻¹))
      rw [hinv, mulMatrix_one, Matrix.det_one, Matrix.det_mul, h0, zero_mul] at hm
      exact one_ne_zero hm
    have hnorm : norm a ≠ 0 := by rwa [norm_eq_det]
    have hinv_eq : a⁻¹ = smul (norm a)⁻¹ (adj a) := rfl
    have h1 : smul (norm a)⁻¹ (ofBase (norm a)) = 1 := by
      change (⟨_, _, _, _, _⟩ : Ext5) = ⟨1, 0, 0, 0, 0⟩
      apply ext' <;> simp [ofBase, inv_mul_cancel₀ hnorm]
    refine eq_inv_of_mul_eq_one_right ?_
    rw [hinv_eq, toSpec_smul, mul_smul_comm, ← toSpec_mul, mul_adj, ← norm_eq_det,
      ← toSpec_smul, h1, toSpec_one]

@[simp] theorem toSpec_div (a b : Ext5) : toSpec (a / b) = toSpec a / toSpec b := by
  rw [div_eq_mul_inv, ← toSpec_inv, ← toSpec_mul]; rfl

/-- The fast and spec quintic extensions are isomorphic rings. -/
def specEquiv : Ext5 ≃+* Spec where
  toFun := toSpec
  invFun := ofSpec
  left_inv := ofSpec_toSpec
  right_inv := toSpec_ofSpec
  map_mul' := toSpec_mul
  map_add' := toSpec_add

@[simp] theorem specEquiv_apply (a : Ext5) : specEquiv a = toSpec a := rfl

/-- The fast quintic extension is isomorphic to the quintic extension over `KoalaBear.Field`. -/
noncomputable def ringEquivZMod : Ext5 ≃+* KoalaBear.Ext5 :=
  specEquiv.trans
    (Ext.ringEquivOfMapPoly ringEquiv.symm ext5Params params (by
      rw [params_eq_map, ExtensionParams.map_poly])).symm

/-! ### Encoding -/

/-- The five coefficient encodings in ascending order. -/
instance : ByteCodec Ext5 where
  width := 5 * ByteCodec.width Field
  toBytes a := ByteCodec.toBytes (#v[a.c0, a.c1, a.c2, a.c3, a.c4] : Vector Field 5)
  ofBytes? b :=
    (ByteCodec.ofBytes? b : Option (Vector Field 5)).map fun v ↦ ⟨v[0], v[1], v[2], v[3], v[4]⟩
  ofBytes?_toBytes a := by simp only [ByteCodec.ofBytes?_toBytes, Option.map_some]; rfl

/-- The fast and spec quintic extensions encode the same element identically. -/
theorem toBytes_toSpec (a : Ext5) : ByteCodec.toBytes (toSpec a) = ByteCodec.toBytes a := by
  have hc : (toSpec a).coeffs.toList = [a.c0, a.c1, a.c2, a.c3, a.c4] := by
    apply List.ext_getElem (by rw [Vector.length_toList]; rfl)
    intro k hk _
    have hk5 : k < 5 := by rw [Vector.length_toList] at hk; exact hk
    have e : (toSpec a).coeffs.toList[k]'hk = Ext.coeffNat (toSpec a) k := by
      rw [Vector.getElem_toList, Ext.coeffNat_of_lt _ (by rw [d_eq]; exact hk5)]; rfl
    rw [e, coeffNat_toSpec _ hk5]
    interval_cases k <;> rfl
  apply Vector.toList_inj.mp
  rw [Ext.toBytes_eq, ByteCodec.toList_toBytes_vector, hc]
  rfl

end Ext5

end KoalaBear.Fast
