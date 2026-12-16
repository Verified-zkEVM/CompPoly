/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregor Mitscha-Baude
-/
module

public import CompPoly.Fields.Extension.Field

/-!
# Base change of extension parameters

`ExtensionParams.map e P` maps the coefficients of `P`'s modulus along a ring homomorphism
`e : F →+* G`, and `ExtensionParams.map_poly` shows that its polynomial is `P.poly.map e`. Along a
ring isomorphism irreducibility transfers (`irreducible_map_ringEquiv`), so an irreducibility
certificate proved over one presentation of a field, such as `ZMod p`, serves every isomorphic
one, such as a Montgomery carrier.
-/

@[expose] public section

namespace CompPoly.Extension

open Polynomial

variable {F G : Type*} [Field F] [Field G]

/-- Irreducibility transfers along a ring isomorphism of the coefficients. -/
theorem irreducible_map_ringEquiv (e : F ≃+* G) {f : F[X]} (h : Irreducible f) :
    Irreducible (f.map (e : F →+* G)) :=
  h.map (mapEquiv e)

namespace ExtensionParams

/-- The parameters with the modulus' coefficients mapped along `e`. -/
def map (e : F →+* G) (P : ExtensionParams F) : ExtensionParams G where
  d := P.d
  two_le := P.two_le
  lower := P.lower.map e
  q := P.q

@[simp] theorem map_d (e : F →+* G) (P : ExtensionParams F) : (P.map e).d = P.d := rfl
@[simp] theorem map_q (e : F →+* G) (P : ExtensionParams F) : (P.map e).q = P.q := rfl

theorem map_poly (e : F →+* G) (P : ExtensionParams F) : (P.map e).poly = P.poly.map e := by
  simp only [poly, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
    Polynomial.map_mul, map_C]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [lowerCoeff, map, Vector.getElem_map]

theorem irreducible_map_poly (e : F ≃+* G) (P : ExtensionParams F) (h : Irreducible P.poly) :
    Irreducible (P.map (e : F →+* G)).poly := by
  rw [map_poly]; exact irreducible_map_ringEquiv e h

end ExtensionParams

/-- Transport an extension along a base-field isomorphism when its modulus maps to the
target modulus. -/
noncomputable def Ext.ringEquivOfMapPoly (e : F ≃+* G) (P : ExtensionParams F)
    (Q : ExtensionParams G) (h : P.poly.map e = Q.poly) : Ext P ≃+* Ext Q :=
  (Ext.ringEquivQuot P).trans
    ((AdjoinRoot.mapRingEquiv e P.poly Q.poly (h ▸ Associated.refl _)).trans
      (Ext.ringEquivQuot Q).symm)

/-- `ringEquivOfMapPoly` applies `e` to each coordinate and returns `0` past the degree. -/
@[simp] theorem Ext.coeffNat_ringEquivOfMapPoly (e : F ≃+* G) (P : ExtensionParams F)
    (Q : ExtensionParams G) (h : P.poly.map e = Q.poly) (x : Ext P) (k : ℕ) :
    Ext.coeffNat (Ext.ringEquivOfMapPoly e P Q h x) k = e (Ext.coeffNat x k) := by
  have hd : P.d = Q.d := by
    rw [← P.natDegree_poly, ← Q.natDegree_poly, ← h, natDegree_map_eq_of_injective e.injective]
  by_cases hk : k < Q.d
  · have hxy : Ext.ringEquivOfMapPoly e P Q h x = Ext.ofFn fun i ↦ e (Ext.coeffNat x i) := by
      apply (Ext.ringEquivQuot Q).injective
      simp only [Ext.ringEquivOfMapPoly, RingEquiv.trans_apply, RingEquiv.apply_symm_apply,
        Ext.ringEquivQuot_apply, Ext.toQuot_rangeForm, ← hd, AdjoinRoot.coe_mapRingEquiv, map_sum,
        map_mul, map_pow, AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of, Ext.rt, AdjoinRoot.map_root]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Ext.coeffNat_of_lt _ (lt_of_lt_of_eq (Finset.mem_range.mp hj) hd), Ext.coeff_ofFn]
        rfl
    rw [hxy, Ext.coeffNat_of_lt _ hk, Ext.coeff_ofFn]
  · rw [Ext.coeffNat_of_ge _ (le_of_not_gt hk),
      Ext.coeffNat_of_ge _ (hd ▸ le_of_not_gt hk), map_zero]

/-- The inverse of `ringEquivOfMapPoly` applies `e.symm` to each coordinate and returns `0` past
the degree. -/
@[simp] theorem Ext.coeffNat_ringEquivOfMapPoly_symm (e : F ≃+* G) (P : ExtensionParams F)
    (Q : ExtensionParams G) (h : P.poly.map e = Q.poly) (y : Ext Q) (k : ℕ) :
    Ext.coeffNat ((Ext.ringEquivOfMapPoly e P Q h).symm y) k = e.symm (Ext.coeffNat y k) :=
  e.eq_symm_apply.mpr <| by
    rw [← Ext.coeffNat_ringEquivOfMapPoly e P Q h, RingEquiv.apply_symm_apply]

end CompPoly.Extension
