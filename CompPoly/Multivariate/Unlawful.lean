/-
Copyright (c) 2025 CompPoly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frantisek Silvasi, Julian Sutherland, Andrei Burdusa
-/
module

public import CompPoly.Multivariate.CMvMonomial
public import CompPoly.Data.ExtTreeMap.ExtTreeMap
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Unlawful multivariate polynomials

This file defines the `Unlawful` type, which represents multivariate polynomials
as a map from monomials to coefficients. Unlike `Lawful`, it does not enforce
the absence of zero coefficients.

## Main definitions

* `CPoly.Unlawful n R`: A map from `CMvMonomial n` to `R`, implemented using `Std.ExtTreeMap`.
-/

@[expose] public section
set_option allowUnsafeReducibility true in
attribute [local reducible] instDecidableEqOfLawfulBEq
attribute [local instance 5] instDecidableEqOfLawfulBEq

namespace CPoly

open Std

/--
  Polynomial in `n` variables with coefficients in `R`.
  Internally represented as a tree map from monomials to coefficients.
-/
abbrev Unlawful (n : ℕ) (R : Type*) : Type _ :=
  Std.ExtTreeMap (CMvMonomial n) R (Ord.compare (α := CMvMonomial n))

section Instances

variable {n : ℕ} {R : Type*}

instance : EmptyCollection (Unlawful n R) := ⟨(∅ : Std.ExtTreeMap (CMvMonomial n) R compare)⟩

instance : Singleton (MonoR n R) (Unlawful n R) :=
  inferInstanceAs (Singleton (MonoR n R) (Std.ExtTreeMap (CMvMonomial n) R compare))

instance : Insert (MonoR n R) (Unlawful n R) :=
  inferInstanceAs (Insert (MonoR n R) (Std.ExtTreeMap (CMvMonomial n) R compare))

instance : LawfulSingleton (MonoR n R) (Unlawful n R) :=
  inferInstanceAs (LawfulSingleton (MonoR n R) (Std.ExtTreeMap (CMvMonomial n) R compare))

instance : Membership (CMvMonomial n) (Unlawful n R) :=
  inferInstanceAs (Membership (CMvMonomial n) (Std.ExtTreeMap (CMvMonomial n) R compare))

@[default_instance]
instance (priority := high) : GetElem (Unlawful n R) (CMvMonomial n) R (fun lp m ↦ m ∈ lp) :=
  inferInstanceAs
    (GetElem (Std.ExtTreeMap (CMvMonomial n) R compare) (CMvMonomial n) R (fun lp m ↦ m ∈ lp))

instance : GetElem? (Unlawful n R) (CMvMonomial n) R (fun lp m ↦ m ∈ lp) :=
  inferInstanceAs
    (GetElem? (Std.ExtTreeMap (CMvMonomial n) R compare) (CMvMonomial n) R (fun lp m ↦ m ∈ lp))

instance : LawfulGetElem (Unlawful n R) (CMvMonomial n) R (fun lp m ↦ m ∈ lp) :=
  inferInstanceAs
    (LawfulGetElem (Std.ExtTreeMap (CMvMonomial n) R compare) (CMvMonomial n) R (fun lp m ↦ m ∈ lp))

end Instances

namespace Unlawful

attribute [grind ext] Std.ExtTreeMap.ext_getElem?

@[ext, grind ext]
lemma ext_getElem? {n R} {t₁ t₂ : Unlawful n R}
    (h : ∀ (k : CMvMonomial n), t₁[k]? = t₂[k]?) : t₁ = t₂ :=
  Std.ExtTreeMap.ext_getElem? h

variable {n : ℕ} {R : Type*}

/-- Construct an `Unlawful` polynomial from a list of monomial-coefficient pairs. -/
@[simp, grind =]
def ofList (l : List (CMvMonomial n × R)) : Unlawful n R := ExtTreeMap.ofList l compare

/-- Extend the number of variables by padding monomials with zeros. -/
def extend (n' : ℕ) (p : Unlawful n R) : Unlawful (n ⊔ n') R :=
  .ofList (p.keys.map (CMvMonomial.extend n') |>.zip p.values)

/-- Check if the polynomial has no zero coefficients. -/
abbrev isNoZeroCoef [Zero R] (p : Unlawful n R) : Prop := ∀ (m : CMvMonomial n), p[m]? ≠ some 0

def toFinset [DecidableEq R] (p : Unlawful n R) : Finset (CMvMonomial n × R) :=
  p.toList.toFinset

/-- The list of monomials present in the polynomial. -/
abbrev monomials (p : Unlawful n R) : List (CMvMonomial n) :=
  p.keys

@[simp]
lemma mem_monomials {m : CMvMonomial n} {up : Unlawful n R} :
    m ∈ up.monomials ↔ m ∈ up := ExtTreeMap.mem_keys

instance [Repr R] : Repr (Unlawful n R) where
  reprPrec p _ :=
    if p.isEmpty then "0" else
    let toFormat : Std.ToFormat (CMvMonomial n × R) :=
      ⟨fun (m, c) => repr c ++ " * " ++ repr m⟩
    @Std.Format.joinSep _ toFormat p.toList " + "

/-- Constant polynomial. -/
@[grind =]
def C [BEq R] [LawfulBEq R] [Zero R] (c : R) : Unlawful n R :=
  if c = 0 then ∅ else .ofList [MonoR.C c]

section

variable {m : ℕ} [Zero R] {x : CMvMonomial n}

section

variable [BEq R] [LawfulBEq R]

instance : OfNat (Unlawful n R) 0 := ⟨C 0⟩

instance [NatCast R] [NeZero m] : OfNat (Unlawful n R) m := ⟨C m⟩

@[simp, grind =]
lemma C_zero : C (n := n) (0 : R) = 0 := rfl

end

@[simp, grind =]
lemma C_zero' : C (n := n) (0 : ℕ) = 0 := rfl

@[simp, grind =]
lemma zero_eq_zero : (Zero.zero : R) = 0 := rfl

lemma zero_eq_empty [BEq R] [LawfulBEq R] : (0 : Unlawful n R) = ∅ := by
  unfold_projs
  simp [C]

@[simp, grind .]
lemma not_mem_C_zero : x ∉ C 0 := by grind

section

variable [BEq R] [LawfulBEq R]

@[simp, grind .]
lemma not_mem_zero : x ∉ (0 : Unlawful n R) := by rw [← C_zero]; grind

@[simp, grind .]
lemma isNoZeroCoef_zero : isNoZeroCoef (n := n) (R := R) 0 := by rw [← C_zero]; grind

end

end

/-- Pointwise addition of coefficients. -/
def add [Add R] (p₁ p₂ : Unlawful n R) : Unlawful n R :=
  p₁.mergeWith (fun _ c₁ c₂ ↦ c₁ + c₂) p₂

instance [Add R] : Add (Unlawful n R) := ⟨add⟩

@[grind =]
protected lemma grind_add_skip [Add R] {p₁ p₂ : Unlawful n R} :
    p₁ + p₂ = p₁.mergeWith (fun _ c₁ c₂ ↦ c₁ + c₂) p₂ := rfl

/-- Addition of `Unlawful` polynomials is commutative when coefficient addition is. -/
protected lemma add_comm [AddCommMagma R] (p₁ p₂ : Unlawful n R) : p₁ + p₂ = p₂ + p₁ :=
  ExtTreeMap.mergeWith_of_comm ⟨add_comm⟩

/-- Add a single monomial-coefficient term to a polynomial. -/
def addMonoR [Add R] (p : Unlawful n R) (term : MonoR n R) : Unlawful n R :=
  p + .ofList [term]

/-- Multiply a polynomial by a single monomial term. -/
def mul₀ [Mul R] (t : MonoR n R) (p : Unlawful n R) : Unlawful n R :=
  .ofList (p.toList.map fun (k, v) => (t.1 + k, t.2 * v))

attribute [grind =] ExtTreeMap.ofList_eq_empty_iff List.map_eq_nil_iff ExtTreeMap.toList_eq_nil_iff

@[simp, grind =]
lemma mul₀_zero [Zero R] [BEq R] [LawfulBEq R] [Mul R] {t : MonoR n R} : mul₀ t 0 = 0 := by
  unfold mul₀
  grind

/-- Polynomial multiplication using a nested fold (distributive law).

`p₁ + p₂` iterates over the entries of `p₂`, so both additions keep the growing accumulator on
the left and merge each per-term map into it. -/
def mul [Mul R] [Add R] [Zero R] [BEq R] [LawfulBEq R] (p₁ p₂ : Unlawful n R) : Unlawful n R :=
  p₁.foldl (init := 0)
    fun p m₁ c₁ ↦
      p + (p₂.foldl (init := 0) fun p' m₂ c₂ ↦ p' + {(m₁ + m₂, c₁ * c₂)})

instance [BEq R] [LawfulBEq R] [Mul R] [Add R] [Zero R] : Mul (Unlawful n R) := ⟨mul⟩

section Neg

variable [Neg R]

/-- Negation (negates all coefficients). -/
def neg (p : Unlawful n R) : Unlawful n R :=
  p.map fun _ v ↦ -v

instance : Neg (Unlawful n R) := ⟨neg⟩

/-- Subtraction. -/
def sub [Add R] (p₁ p₂ : Unlawful n R) : Unlawful n R :=
  Unlawful.add p₁ (-p₂)

instance [Add R] : Sub (Unlawful n R) := ⟨sub⟩

end Neg

/-- Return the term with the lexicographically largest monomial. -/
def leadingTerm? : Unlawful n R → Option (MonoR n R) :=
  ExtTreeMap.maxEntry?

/-- Return the lexicographically largest monomial. -/
def leadingMonomial? : Unlawful n R → Option (CMvMonomial n) :=
  .map Prod.fst ∘ Unlawful.leadingTerm?

instance instDecidableEq [DecidableEq R] : DecidableEq (Unlawful n R) := fun x y ↦
  if h : x.toList = y.toList
  then Decidable.isTrue (ExtTreeMap.ext_toList (h ▸ List.perm_rfl))
  else Decidable.isFalse (by grind)

def coeff {R : Type*} {n : ℕ} [Zero R] (m : CMvMonomial n) (p : Unlawful n R) : R :=
  p[m]?.getD 0

@[simp, grind =]
lemma filter_get {R : Type*} [BEq R] [LawfulBEq R] {v : R} {m : CMvMonomial n} (a : Unlawful n R) :
    (ExtTreeMap.filter (fun _ c => c != v) a)[m]?.getD v = a[m]?.getD v := by
  grind

lemma add_getD? [AddZeroClass R] {m : CMvMonomial n} {p q : Unlawful n R} :
    (p.add q)[m]?.getD 0 = p[m]?.getD 0 + q[m]?.getD 0 := by
  unfold Unlawful.add
  by_cases m ∈ p <;> by_cases m ∈ q <;> grind [add_zero, zero_add]

end Unlawful

end CPoly
