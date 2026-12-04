/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrien Lacombe
-/
module

public import CompPoly.Fields.Mersenne31.Circle
public meta import CompPoly.Fields.Mersenne31.Circle
import Mathlib.Tactic.Ring

/-!
# Mersenne31 Circle Domain Tests

Public-API proofs and executable regression checks for the STWO-style Mersenne31
circle group and domain shapes. Ordinary imports deliberately do not expose implementation bodies.
-/

public section

namespace Mersenne31.Circle

example : OnCircle generatorX generatorY := generator_onCircle

example : OnCircle generatorX generatorY := by
  simp only [generatorX_eq, generatorY_eq]
  decide

example : Point := ⟨2, 1268011823, by decide⟩

example : ¬ OnCircle 0 0 := by decide

example : generatorX = 2 := generatorX_eq

example : generatorY = 1268011823 := generatorY_eq

example : generator.x = 2 := generator_x

example : generator.y = 1268011823 := generator_y

example (p q r : Point) : (p + q) + r = p + (q + r) := add_assoc p q r

example : AddCommGroup Point := inferInstance

section
-- Check that the group reuses these instances, without unfolding them to compare operations.
attribute [local irreducible] Point.instAdd Point.instZero Point.instNeg

example : Point.instAddCommGroup.toAdd = Point.instAdd := by
  with_reducible_and_instances rfl

example : Point.instAddCommGroup.toZero = Point.instZero := by
  with_reducible_and_instances rfl

example : Point.instAddCommGroup.toNeg = Point.instNeg := by
  with_reducible_and_instances rfl

example : (inferInstance : AddSemigroup Point) = Point.instAddCommGroup.toAddSemigroup := by
  with_reducible_and_instances rfl

end

example (p : Point) : (0 : Point) + p = p := zero_add p

example (p : Point) : (0 : Nat) • p = 0 := zero_nsmul _

example (p q : Point) : p + q = q + p := add_comm _ _

example (p : Point) : -p + p = 0 := neg_add_cancel _

example (p : Point) : (-p).x = p.x := by
  simp only [Point.conjugate_x]

example (c : Coset) : (CircleDomain.new c).halfCoset = c := by
  simp only [CircleDomain.new_halfCoset]

example (c : Coset) (_h : c.indexAt 600 = 0) : True := by
  simp at _h
  trivial

example (c : Coset) :
    c.indexAt 600 = c.initialIndex + c.stepSize * (600 : CirclePointIndex) := by
  simp

example (c : Coset) (i : Nat) : c.conjugate.indexAt (i + 1) = -c.indexAt (i + 1) := by
  simp

example (c : Coset) (i : Nat) :
    c.conjugate.indexAt (i + 1) = -(c.indexAt i + c.stepSize) := by
  rw [Coset.conjugate_indexAt, Coset.indexAt_succ]

example (p q : Point) : (p + q).x = p.x * q.x - p.y * q.y := by
  simp only [Point.add_x]

example (p q : Point) : (p + q).y = p.x * q.y + p.y * q.x := by
  simp only [Point.add_y]

example (p : Point) : p.antipode.antipode = p := by
  apply Point.ext
  · simp only [Point.antipode_x, neg_neg]
  · simp only [Point.antipode_y, neg_neg]

example (p : Point) : p + (-p) = 0 := by
  apply Point.ext
  · simpa only [Point.add_x, Point.conjugate_x, Point.conjugate_y, Point.zero_x,
      mul_neg, sub_neg_eq_add, OnCircle, pow_two] using p.onCircle
  · simp only [Point.add_y, Point.conjugate_x, Point.conjugate_y, Point.zero_y]
    ring

example (c : Coset) : c.size = 2 ^ c.logSize := by
  simp only [Coset.size_eq]

example (i : CirclePointIndex) (n : Nat) (h : n ≤ logOrder) :
    (Coset.new i n h).initialIndex = i ∧
      (Coset.new i n h).stepSize = CirclePointIndex.subgroupGen n h ∧
      (Coset.new i n h).logSize = n := by
  simp only [Coset.new_initialIndex, Coset.new_stepSize, Coset.new_logSize, and_self]

example (n : Nat) (h : n ≤ logOrder) :
    (Coset.subgroup n h).initialIndex = 0 ∧
      (Coset.subgroup n h).stepSize = CirclePointIndex.subgroupGen n h ∧
      (Coset.subgroup n h).logSize = n := by
  simp only [Coset.subgroup_eq, Coset.new_initialIndex, Coset.new_stepSize,
    Coset.new_logSize, and_self]

example (n : Nat) (h : n + 1 ≤ logOrder) :
    (Coset.odds n h).initialIndex = CirclePointIndex.subgroupGen (n + 1) h ∧
      (Coset.odds n h).stepSize =
        CirclePointIndex.subgroupGen n (Nat.le_trans (Nat.le_succ n) h) ∧
      (Coset.odds n h).logSize = n := by
  simp only [Coset.odds_eq, Coset.new_initialIndex, Coset.new_stepSize,
    Coset.new_logSize, and_self]

example (n : Nat) (h : n + 2 ≤ logOrder) :
    (Coset.halfOdds n h).initialIndex = CirclePointIndex.subgroupGen (n + 2) h ∧
      (Coset.halfOdds n h).stepSize =
        CirclePointIndex.subgroupGen n (Nat.le_trans (Nat.le_add_right n 2) h) ∧
      (Coset.halfOdds n h).logSize = n := by
  simp only [Coset.halfOdds_eq, Coset.new_initialIndex, Coset.new_stepSize,
    Coset.new_logSize, and_self]

example (i : CirclePointIndex) : CirclePointIndex.toPoint i = i.val • generator := by
  fail_if_success rfl
  rw [CirclePointIndex.toPoint_def]

example (c : Coset) (i : Nat) : c.pointAt i =
    (c.initialIndex + c.stepSize * (i : CirclePointIndex)).val • generator := by
  rw [Coset.pointAt_def, CirclePointIndex.toPoint_def, Coset.indexAt_eq]

example (D : CircleDomain) : D.logSize = D.halfCoset.logSize + 1 := by
  rw [CircleDomain.logSize_eq]

example (D : CircleDomain) : D.size = 2 ^ (D.halfCoset.logSize + 1) := by
  rw [CircleDomain.size_eq, CircleDomain.logSize_eq]

example (D : CircleDomain) : D.indexAt 0 = D.halfCoset.initialIndex := by
  rw [CircleDomain.indexAt_left, Coset.indexAt_zero]
  rw [Coset.size_eq]
  exact pow_pos (by decide) _

example (D : CircleDomain) : D.indexAt (D.halfCoset.size + 0) =
    -D.halfCoset.initialIndex := by
  simp

example (D : CircleDomain) : D.indexAt D.halfCoset.size = -D.halfCoset.initialIndex := by
  simp

example (D : CircleDomain) (i : Nat) : D.pointAt i =
    (if i < D.halfCoset.size then D.halfCoset.indexAt i
      else D.halfCoset.conjugate.indexAt (i - D.halfCoset.size)).val • generator := by
  rw [CircleDomain.pointAt_def, CirclePointIndex.toPoint_def, CircleDomain.indexAt_def]

example (c : CanonicCoset) : c.coset.stepSize = CirclePointIndex.subgroupGen c.logSize
    (Nat.le_trans (Nat.le_succ _) c.logSize_succ_le_logOrder) := by
  rw [CanonicCoset.coset_eq, Coset.odds_eq, Coset.new_stepSize]

example (c : CanonicCoset) :
    c.halfCoset.stepSize = CirclePointIndex.subgroupGen (c.logSize - 1)
      (Nat.le_trans (Nat.sub_le _ _)
        (Nat.le_trans (Nat.le_succ _) c.logSize_succ_le_logOrder)) := by
  rw [CanonicCoset.halfCoset_eq, Coset.halfOdds_eq, Coset.new_stepSize]

example (c : CanonicCoset) : c.circleDomain.halfCoset = c.halfCoset := by
  rw [CanonicCoset.circleDomain_eq, CircleDomain.new_halfCoset]

example (c : CanonicCoset) : c.circleDomain.logSize = c.logSize := by simp

example (c : CanonicCoset) : c.circleDomain.size = 2 ^ c.logSize := by simp

example : OnCircle (generator + generator).x (generator + generator).y :=
  (generator + generator).onCircle

example : OnCircle (Point.antipode generator).x (Point.antipode generator).y :=
  (Point.antipode generator).onCircle

#guard logOrder = 31
#guard order = 2147483648
#guard ((2147483648 : Nat) : CirclePointIndex) = 0

example : CirclePointIndex.generator = 1 := by simp

example : CirclePointIndex.subgroupGen 5 (by decide) =
    ((2 ^ 26 : Nat) : CirclePointIndex) := by
  rw [CirclePointIndex.subgroupGen_eq]
  rfl

example : CirclePointIndex.toPoint 0 = 0 := by
  simp

example : CirclePointIndex.toPoint CirclePointIndex.generator = generator := by
  simp

example : addOrderOf generator = 2 ^ 31 := addOrderOf_generator

example : Function.Injective CirclePointIndex.toPoint := CirclePointIndex.toPoint_injective

example (i j : CirclePointIndex) :
    CirclePointIndex.toPoint i = CirclePointIndex.toPoint j ↔ i = j := by
  simp only [CirclePointIndex.toPoint_inj]

example (i : CirclePointIndex) : CirclePointIndex.toPoint i = 0 ↔ i = 0 := by
  rw [← CirclePointIndex.toPoint_zero, CirclePointIndex.toPoint_inj]

example (i : CirclePointIndex) :
    addOrderOf (CirclePointIndex.toPoint i) = addOrderOf i :=
  CirclePointIndex.addOrderOf_toPoint i

example (n : Nat) (h : n ≤ logOrder) :
    addOrderOf (CirclePointIndex.toPoint (CirclePointIndex.subgroupGen n h)) = 2 ^ n := by
  rw [CirclePointIndex.addOrderOf_toPoint, CirclePointIndex.addOrderOf_subgroupGen]

example : addOrderOf (CirclePointIndex.subgroupGen 0 (by decide)) = 1 :=
  CirclePointIndex.addOrderOf_subgroupGen 0 (by decide)

example : addOrderOf (CirclePointIndex.subgroupGen 1 (by decide)) = 2 :=
  CirclePointIndex.addOrderOf_subgroupGen 1 (by decide)

example : addOrderOf (CirclePointIndex.subgroupGen 30 (by decide)) = 2 ^ 30 :=
  CirclePointIndex.addOrderOf_subgroupGen 30 (by decide)

example : addOrderOf (CirclePointIndex.subgroupGen 31 (by decide)) = 2 ^ 31 :=
  CirclePointIndex.addOrderOf_subgroupGen 31 (by decide)

example (i : CirclePointIndex) (n : Nat) (h : n ≤ logOrder) :
    (Coset.new i n h).Valid := Coset.new_valid i n h

example : (Coset.subgroup 0 (by decide)).Valid := Coset.subgroup_valid _ _

example : (Coset.subgroup 31 (by decide)).Valid := Coset.subgroup_valid _ _

example : (Coset.odds 30 (by decide)).Valid := Coset.odds_valid _ _

example : (Coset.halfOdds 29 (by decide)).Valid := Coset.halfOdds_valid _ _

example (c : Coset) : c.Valid ↔ addOrderOf c.stepSize = c.size := by
  fail_if_success rfl
  exact c.valid_iff

example (c : Coset) (hc : c.Valid) : c.conjugate.Valid := by
  simpa only [Coset.conjugate_valid_iff] using hc

example (c : Coset) (hc : c.Valid) (i j : Fin c.size)
    (h : c.indexAt i.val = c.indexAt j.val) : i = j := c.indexAt_injective hc h

example (c : Coset) (hc : c.Valid) (i j : Fin c.size)
    (h : c.pointAt i.val = c.pointAt j.val) : i = j := c.pointAt_injective hc h

example (c : Coset) (hc : c.Valid) :
    Nat.card (Set.range (fun i : Fin c.size => c.indexAt i.val)) = c.size :=
  c.card_range_indexAt hc

example (c : Coset) (hc : c.Valid) :
    Nat.card (Set.range (fun i : Fin c.size => c.pointAt i.val)) = c.size :=
  c.card_range_pointAt hc

example (c : CanonicCoset) :
    Function.Injective (fun i : Fin c.coset.size => c.coset.pointAt i.val) :=
  c.coset.pointAt_injective c.coset_valid

example (c : CanonicCoset) :
    Nat.card (Set.range (fun i : Fin c.halfCoset.size => c.halfCoset.pointAt i.val)) =
      c.halfCoset.size := c.halfCoset.card_range_pointAt c.halfCoset_valid

-- A size-two indexing shape with a zero step does not satisfy the exact-order condition.
example : ¬ (Coset.mk 0 0 1 (by decide)).Valid := by
  rw [Coset.valid_iff, Coset.size_eq]
  simp only [addOrderOf_zero, pow_one]
  decide

-- A valid singleton half coset can still overlap its conjugate.
example : (CircleDomain.new (Coset.subgroup 0 (by decide))).indexAt 0 =
    (CircleDomain.new (Coset.subgroup 0 (by decide))).indexAt 1 := by
  rw [CircleDomain.indexAt_def, CircleDomain.indexAt_def]
  simp only [CircleDomain.new_halfCoset, Coset.size_eq, Coset.subgroup_eq,
    Coset.new_logSize, pow_zero, Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false,
    Nat.sub_self, Coset.indexAt_zero, Coset.new_initialIndex, Coset.conjugate_initialIndex,
    neg_zero]

example : ¬ (CircleDomain.new (Coset.subgroup 0 (by decide))).Valid := by
  intro h
  obtain ⟨_, disjoint⟩ := (CircleDomain.valid_iff _).mp h
  have hsize : 0 < (CircleDomain.new (Coset.subgroup 0 (by decide))).halfCoset.size := by
    rw [CircleDomain.new_halfCoset, Coset.size_eq]
    exact pow_pos (by decide) _
  apply disjoint ⟨0, hsize⟩ ⟨0, hsize⟩
  simp only [CircleDomain.new_halfCoset, Coset.indexAt_zero, Coset.subgroup_eq,
    Coset.new_initialIndex, neg_zero]

example (D : CircleDomain) (h : D.Valid) :
    Function.Injective (fun i : Fin D.size => D.pointAt i.val) := D.pointAt_injective h

example (c : CanonicCoset) :
    Set.range (fun i : Fin c.circleDomain.size => c.circleDomain.pointAt i.val) =
      Set.range (fun i : Fin c.coset.size => c.coset.pointAt i.val) := c.range_circleDomain_pointAt

example (c : CanonicCoset) (j : Fin c.coset.size) :
    ∃! i : Fin c.circleDomain.size, c.circleDomain.pointAt i.val = c.coset.pointAt j.val :=
  c.existsUnique_circleDomain_pointAt j

-- At log size 2, domain positions 1, 2, and 3 visit coset positions 2, 3, and 1.
example : let c : CanonicCoset := ⟨2, by decide, by decide⟩
    c.circleDomain.indexAt 1 = c.coset.indexAt 2 ∧
      c.circleDomain.indexAt 2 = c.coset.indexAt 3 ∧
      c.circleDomain.indexAt 3 = c.coset.indexAt 1 := by
  intro c
  have hhalf : c.halfCoset.size = 2 := by
    rw [CanonicCoset.halfCoset_eq, Coset.halfOdds_eq, Coset.size_eq, Coset.new_logSize]
    rfl
  have hfull : c.coset.size = 4 := by
    rw [CanonicCoset.coset_size_eq_two_mul_halfSize, hhalf]
  have h2 := c.circleDomain_indexAt_right 0 (by omega)
  have h3 := c.circleDomain_indexAt_right 1 (by omega)
  rw [hhalf, hfull] at h2 h3
  exact ⟨c.circleDomain_indexAt_left 1 (by omega), h2, h3⟩

-- Both endpoint cardinalities follow symbolically, including the billion-point domain.
example : let c : CanonicCoset := ⟨1, by decide, by decide⟩
    Nat.card (Set.range (fun i : Fin c.circleDomain.size => c.circleDomain.pointAt i.val)) =
      2 := by
  intro c
  rw [CircleDomain.card_range_pointAt _ c.circleDomain_valid, CanonicCoset.circleDomain_size]
  rfl

example : let c : CanonicCoset := ⟨30, by decide, by decide⟩
    Nat.card (Set.range (fun i : Fin c.circleDomain.size => c.circleDomain.pointAt i.val)) =
      2 ^ 30 := by
  intro c
  rw [CircleDomain.card_range_pointAt _ c.circleDomain_valid, CanonicCoset.circleDomain_size]

example : order • generator = 0 := order_nsmul_generator

example : (2 ^ 30 : Nat) • generator = Point.antipode 0 := generator_half_order

example (i j : CirclePointIndex) :
    CirclePointIndex.toPoint (i + j) = CirclePointIndex.toPoint i + CirclePointIndex.toPoint j := by
  simp only [CirclePointIndex.toPoint_add]

example (i : CirclePointIndex) :
    CirclePointIndex.toPoint (-i) = -CirclePointIndex.toPoint i := by
  simp only [CirclePointIndex.toPoint_neg]

example (i j : CirclePointIndex) :
    CirclePointIndex.toPoint (i - j) = CirclePointIndex.toPoint i - CirclePointIndex.toPoint j := by
  simp only [CirclePointIndex.toPoint_sub]

example (i : CirclePointIndex) (n : Nat) :
    CirclePointIndex.toPoint (n • i) = n • CirclePointIndex.toPoint i := by
  simpa only [CirclePointIndex.toPointHom_apply] using
    map_nsmul CirclePointIndex.toPointHom n i

#guard (List.range 64).all fun n =>
  let actual := n • generator
  let expected := nsmulRec n generator
  actual.x == expected.x && actual.y == expected.y

#guard (CirclePointIndex.toPoint (-1)).x = generator.x
#guard (CirclePointIndex.toPoint (-1)).y = -generator.y

-- Pin both half-order and full-order behavior, independently of reduction modulo the index order.
#guard ((2 ^ 30 : Nat) • generator).x = -1
#guard ((2 ^ 30 : Nat) • generator).y = 0
#guard ((2 ^ 31 : Nat) • generator).x = 1
#guard ((2 ^ 31 : Nat) • generator).y = 0
#guard ((-(2 ^ 30) : Int) • generator).x = -1
#guard ((-(2 ^ 30) : Int) • generator).y = 0
#guard ((-1 : Int) • generator).y = -generator.y
#guard (CirclePointIndex.toPoint ((2 ^ 30 : Nat) : CirclePointIndex)).x = -1
#guard (CirclePointIndex.toPoint ((2 ^ 30 : Nat) : CirclePointIndex)).y = 0

example : CirclePointIndex.subgroupGen 0 (by decide) = 0 := by
  simp

example : CirclePointIndex.subgroupGen logOrder (by decide) = CirclePointIndex.generator := by
  simp

example : (n : Nat) → n ≤ logOrder → CirclePointIndex := CirclePointIndex.subgroupGen

example : True := by
  fail_if_success
    have _ := CirclePointIndex.subgroupGen 32 (by decide)
  fail_if_success
    have _ := CirclePointIndex.subgroupGen 100 (by decide)
  trivial

meta section

/-- A small half-coset fixture for executable regression checks. -/
def smallHalfCoset : Coset :=
  Coset.halfOdds 3 (by decide)

#guard smallHalfCoset.size = 8
#guard smallHalfCoset.stepSize.val = 268435456

example : smallHalfCoset.indexAt 0 = smallHalfCoset.initialIndex := by
  simp [smallHalfCoset]

example (i : Nat) : smallHalfCoset.conjugate.indexAt i = -smallHalfCoset.indexAt i := by
  simp [smallHalfCoset]

/-- A small circle-domain fixture built from `smallHalfCoset`. -/
def smallDomain : CircleDomain :=
  CircleDomain.new smallHalfCoset

#guard smallDomain.logSize = 4
#guard smallDomain.size = 16

example (i : Nat) :
    smallDomain.indexAt (smallHalfCoset.size + i) = -smallHalfCoset.indexAt i := by
  simpa only [smallDomain, CircleDomain.new_halfCoset] using
    CircleDomain.indexAt_right smallDomain i

/-- A small canonical-coset fixture for domain-shape checks. -/
def smallCanonicCoset : CanonicCoset where
  logSize := 4
  one_le_logSize := by decide
  logSize_succ_le_logOrder := by decide

#guard smallCanonicCoset.coset.logSize = 4
#guard smallCanonicCoset.halfCoset.logSize = 3
#guard smallCanonicCoset.circleDomain.logSize = 4
#guard smallCanonicCoset.circleDomain.size = 16

#guard (smallCanonicCoset.circleDomain.indexAt 0).val = 67108864
#guard (smallCanonicCoset.circleDomain.pointAt 0).x = 1179735656
#guard (smallCanonicCoset.circleDomain.pointAt 0).y = 1241207368
#guard (smallCanonicCoset.circleDomain.indexAt 1).val = 335544320
#guard (smallCanonicCoset.circleDomain.pointAt 1).x = 1415090252
#guard (smallCanonicCoset.circleDomain.pointAt 1).y = 2112881577

#guard ((List.range 16).map fun i =>
  let p := smallCanonicCoset.circleDomain.pointAt i
  (p.x, p.y)).eraseDups.length = 16

#guard ((List.range 16).map fun i => (smallCanonicCoset.circleDomain.indexAt i).val).mergeSort
    (fun a b => decide (a ≤ b)) ==
  ((List.range 16).map fun i => (smallCanonicCoset.coset.indexAt i).val).mergeSort
    (fun a b => decide (a ≤ b))

#guard (List.range smallCanonicCoset.circleDomain.size).all fun i =>
  let p := smallCanonicCoset.circleDomain.pointAt i
  p.x ^ 2 + p.y ^ 2 == (1 : Field)

#guard (List.range smallHalfCoset.size).all fun i =>
  let p := smallDomain.pointAt i
  let q := smallDomain.pointAt (smallHalfCoset.size + i)
  p.x == q.x && p.y == -q.y

end

end Mersenne31.Circle
