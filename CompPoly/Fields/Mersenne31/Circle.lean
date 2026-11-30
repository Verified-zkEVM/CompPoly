/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrien Lacombe
-/
module

public import CompPoly.Fields.Mersenne31.Basic
public import Mathlib.GroupTheory.OrderOfElement
meta import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-!
# Mersenne31 Circle Domains

This module mirrors the structural circle-domain layer used by STWO over the
Mersenne31 field. It records the circle equation, the STWO M31 circle generator,
index arithmetic modulo the circle order, and the coset/domain shapes used by
canonical circle domains.

Circle points form an additive commutative group, with binary scalar multiplication.
The STWO generator has order `2^31`, and `CirclePointIndex.toPoint` is injective and
respects addition. Each subgroup step has the requested exact order.

`Coset.Valid` requires the step order to equal the declared size. Standard constructors
satisfy it; valid cosets enumerate distinct indices and points and have the declared
range cardinality. A valid circle domain has disjoint halves and enumerates distinct
points. The canonical domain enumerates the entire canonical coset: it lists the even
coset positions in ascending order, then the odd positions in descending order.
-/

public section

namespace Mersenne31
namespace Circle

/-- Predicate for points on the circle `x^2 + y^2 = 1`. -/
@[expose]
def OnCircle (x y : Field) : Prop :=
  x ^ 2 + y ^ 2 = 1

instance (x y : Field) : Decidable (OnCircle x y) := by
  unfold OnCircle
  infer_instance

/-- A point on the Mersenne31 circle. -/
structure Point where
  x : Field
  y : Field
  onCircle : OnCircle x y

namespace Point

/-- Two circle points are equal when both coordinates are equal. -/
@[ext]
theorem ext {p q : Point} (hx : p.x = q.x) (hy : p.y = q.y) : p = q := by
  cases p
  cases q
  simp_all

/-- The identity point of the circle group. -/
def zero : Point where
  x := 1
  y := 0
  onCircle := by
    simp [OnCircle]

/-- The circle-group inverse, equal to complex conjugation. -/
def conjugate (p : Point) : Point where
  x := p.x
  y := -p.y
  onCircle := by
    simpa [OnCircle, pow_two] using p.onCircle

/-- The antipodal point, obtained by negating both coordinates. -/
def antipode (p : Point) : Point where
  x := -p.x
  y := -p.y
  onCircle := by
    simpa [OnCircle, pow_two] using p.onCircle

/-- Circle-group addition, written as multiplication of complex coordinates. -/
def add (p q : Point) : Point where
  x := p.x * q.x - p.y * q.y
  y := p.x * q.y + p.y * q.x
  onCircle := by
    dsimp [OnCircle]
    calc
      (p.x * q.x - p.y * q.y) ^ 2 + (p.x * q.y + p.y * q.x) ^ 2 =
          (p.x ^ 2 + p.y ^ 2) * (q.x ^ 2 + q.y ^ 2) := by
        ring
      _ = 1 := by
        rw [p.onCircle, q.onCircle]
        ring

instance : Zero Point := ⟨zero⟩

instance : Neg Point := ⟨conjugate⟩

instance : Add Point := ⟨add⟩

private theorem add_assoc_aux (p q r : Point) : (p + q) + r = p + (q + r) := by
  apply Point.ext
  · change (p.x * q.x - p.y * q.y) * r.x - (p.x * q.y + p.y * q.x) * r.y =
      p.x * (q.x * r.x - q.y * r.y) - p.y * (q.x * r.y + q.y * r.x)
    ring
  · change (p.x * q.x - p.y * q.y) * r.y + (p.x * q.y + p.y * q.x) * r.x =
      p.x * (q.x * r.y + q.y * r.x) + p.y * (q.x * r.x - q.y * r.y)
    ring

/-- The identity point has x-coordinate one. -/
@[simp]
theorem zero_x : (0 : Point).x = 1 := by rfl

/-- The identity point has y-coordinate zero. -/
@[simp]
theorem zero_y : (0 : Point).y = 0 := by rfl

/-- Conjugation preserves the x-coordinate. -/
@[simp]
theorem conjugate_x (p : Point) : (-p).x = p.x := by rfl

/-- Conjugation negates the y-coordinate. -/
@[simp]
theorem conjugate_y (p : Point) : (-p).y = -p.y := by rfl

/-- Circle points with the same x-coordinate are equal or conjugate. -/
theorem eq_or_eq_neg_of_x_eq {p q : Point} (hx : p.x = q.x) : p = q ∨ p = -q := by
  have hp := p.onCircle
  have hq := q.onCircle
  change p.x ^ 2 + p.y ^ 2 = 1 at hp
  change q.x ^ 2 + q.y ^ 2 = 1 at hq
  rw [hx] at hp
  have hy : p.y ^ 2 = q.y ^ 2 := add_left_cancel (hp.trans hq.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
  · exact Or.inl (Point.ext hx h)
  · exact Or.inr (Point.ext (hx.trans (Point.conjugate_x q).symm)
      (h.trans (Point.conjugate_y q).symm))

/-- The antipode negates the x-coordinate. -/
@[simp]
theorem antipode_x (p : Point) : p.antipode.x = -p.x := by rfl

/-- The antipode negates the y-coordinate. -/
@[simp]
theorem antipode_y (p : Point) : p.antipode.y = -p.y := by rfl

/-- The x-coordinate of circle addition. -/
@[simp]
theorem add_x (p q : Point) : (p + q).x = p.x * q.x - p.y * q.y := by rfl

/-- The y-coordinate of circle addition. -/
@[simp]
theorem add_y (p q : Point) : (p + q).y = p.x * q.y + p.y * q.x := by rfl

private theorem zero_add_aux (p : Point) : (0 : Point) + p = p := by
  obtain ⟨px, py, hp⟩ := p
  apply Point.ext
  · change (1 : Field) * px - (0 : Field) * py = px
    ring
  · change (1 : Field) * py + (0 : Field) * px = py
    ring

instance : AddCommGroup Point where
  add_assoc := private add_assoc_aux
  zero_add := private zero_add_aux
  add_zero p := by
    apply Point.ext
    · simp only [add_x, zero_x, zero_y, mul_one, mul_zero, sub_zero]
    · simp only [add_y, zero_x, zero_y, mul_one, mul_zero, zero_add]
  add_comm p q := by
    apply Point.ext
    · simp only [add_x]
      ring
    · simp only [add_y]
      ring
  neg_add_cancel p := by
    apply Point.ext
    · change p.x * p.x - (-p.y) * p.y = 1
      simpa only [neg_mul, sub_neg_eq_add, OnCircle, pow_two] using p.onCircle
    · change p.x * p.y + (-p.y) * p.x = 0
      ring
  nsmul := nsmulBinRec
  nsmul_zero := nsmulBinRec_zero
  nsmul_succ := @nsmulBinRec_succ Point { add_assoc := private add_assoc_aux } _
  zsmul := zsmulRec nsmulBinRec
  zsmul_zero' := nsmulBinRec_zero
  zsmul_succ' := @nsmulBinRec_succ Point { add_assoc := private add_assoc_aux } _

end Point

/-- STWO's Mersenne31 circle generator x-coordinate. -/
def generatorX : Field := 2

/-- STWO's Mersenne31 circle generator y-coordinate. -/
def generatorY : Field := 1268011823

/-- The STWO generator's x-coordinate constant is two. -/
@[simp]
theorem generatorX_eq : generatorX = 2 := by rfl

/-- The value of the STWO generator's y-coordinate constant. -/
@[simp]
theorem generatorY_eq : generatorY = 1268011823 := by rfl

/-- STWO's Mersenne31 circle generator lies on `x^2 + y^2 = 1`. -/
theorem generator_onCircle : OnCircle generatorX generatorY := by
  change ((2 : Field) ^ 2 + (1268011823 : Field) ^ 2 = 1)
  decide

/-- STWO's generator for the Mersenne31 circle group. -/
def generator : Point where
  x := generatorX
  y := generatorY
  onCircle := generator_onCircle

/-- The STWO generator has x-coordinate two. -/
@[simp]
theorem generator_x : generator.x = 2 := by rfl

/-- The STWO generator's y-coordinate. -/
@[simp]
theorem generator_y : generator.y = 1268011823 := by rfl

-- Each step checks supplied coordinates, avoiding exponential unfolding of repeated doubling.
private def checkDoublings (p : Field × Field) : List (Field × Field) → Bool
  | [] => decide (p = (-1, 0))
  | q :: qs => decide (q = (p.1 * p.1 - p.2 * p.2, p.1 * p.2 + p.2 * p.1)) &&
      checkDoublings q qs

private theorem checkDoublings_sound (qs : List (Field × Field)) (p : Point)
    (h : checkDoublings (p.x, p.y) qs = true) :
    (((2 ^ qs.length : Nat) • p).x, ((2 ^ qs.length : Nat) • p).y) = (-1, 0) := by
  induction qs generalizing p with
  | nil =>
    simpa only [checkDoublings, decide_eq_true_eq, List.length_nil, pow_zero, one_nsmul]
      using h
  | cons q qs ih =>
    simp only [checkDoublings, Bool.and_eq_true, decide_eq_true_eq] at h
    have hcoords : ((p + p).x, (p + p).y) = q := by
      simpa only [Point.add_x, Point.add_y] using h.1.symm
    have hnext : checkDoublings ((p + p).x, (p + p).y) qs = true := by
      rw [hcoords]
      exact h.2
    simpa only [List.length_cons, pow_succ, mul_smul, two_nsmul] using ih (p + p) hnext

-- Regenerate with
-- `uv run --no-project --python 3.12 python scripts/gen_mersenne31_circle_certificate.py`.
private def generatorDoublings : List (Field × Field) :=
  [(7, 777079998), (97, 141701737), (18817, 1720333214),
   (708158977, 683185920), (334835419, 1444967316), (2042371533, 1362265296),
   (212706801, 1223819887), (421007138, 256177860), (6346213, 905523693),
   (1022251061, 788094511), (1633461177, 574296567), (595037635, 2111542451),
   (1799120754, 343598868), (438833264, 1327019128), (1389168750, 838891026),
   (1543902459, 1632329423), (1330239767, 1446369578), (1420207432, 2023238517),
   (2015554631, 1088093947), (996212859, 1140996376), (1434706457, 1835793811),
   (13610297, 1064696601), (785043271, 1260750973), (838195206, 1774253895),
   (579625837, 1690787918), (1179735656, 1241207368), (590768354, 978592373),
   (32768, 2147450879), (0, 2147483646), (2147483646, 0)]

private theorem generatorDoublings_valid :
    checkDoublings (generator.x, generator.y) generatorDoublings = true := by
  decide

/-- The half-order multiple of the STWO generator is the antipode of the identity. -/
theorem generator_half_order : (2 ^ 30 : Nat) • generator = Point.antipode 0 := by
  have h := checkDoublings_sound generatorDoublings generator generatorDoublings_valid
  change (((2 ^ 30 : Nat) • generator).x, ((2 ^ 30 : Nat) • generator).y) = (-1, 0) at h
  apply Point.ext
  · simpa only [Point.antipode_x, Point.zero_x] using congrArg Prod.fst h
  · simpa only [Point.antipode_y, Point.zero_y, neg_zero] using congrArg Prod.snd h

/-- The log order of STWO's Mersenne31 circle group. -/
@[expose, reducible]
def logOrder : Nat := 31

/-- The order of the Mersenne31 circle-index group, `2^31`. -/
@[expose, reducible]
def order : Nat := 2 ^ logOrder

/-- The circle-index modulus annihilates the STWO generator. -/
theorem order_nsmul_generator : order • generator = 0 := by
  -- Keep the exponent symbolic: changing the full scalar directly unfolds too much here.
  simp only [order, logOrder]
  rw [show (31 : Nat) = 30 + 1 from rfl]
  rw [pow_succ', mul_smul, two_nsmul, generator_half_order]
  apply Point.ext
  · simp only [Point.add_x, Point.antipode_x, Point.antipode_y, Point.zero_x,
      Point.zero_y, neg_zero, neg_mul_neg, mul_one, mul_zero, sub_zero]
  · simp only [Point.add_y, Point.antipode_x, Point.antipode_y, Point.zero_y,
      neg_zero, mul_zero, zero_mul, add_zero]

/-- The STWO Mersenne31 circle generator has exact additive order `2^31`. -/
@[simp]
theorem addOrderOf_generator : addOrderOf generator = 2 ^ 31 := by
  apply addOrderOf_eq_prime_pow (p := 2) (n := 30)
  · intro h
    have hx := congrArg Point.x (generator_half_order.symm.trans h)
    have hne : (-1 : Field) ≠ 1 := by decide
    exact hne (by simpa only [Point.antipode_x, Point.zero_x] using hx)
  · exact order_nsmul_generator

/-- Integer index for multiples of the Mersenne31 circle generator. -/
abbrev CirclePointIndex := ZMod order

namespace CirclePointIndex

/-- The distinguished generator index. -/
def generator : CirclePointIndex := 1

/-- The distinguished generator index is one. -/
@[simp]
theorem generator_eq : generator = 1 := by rfl

/-- Subgroup generator index for the subgroup of order `2^logSize`.
The explicit bound rules out truncated subtraction for out-of-range inputs. -/
def subgroupGen (logSize : Nat) (_hlogSize : logSize ≤ logOrder) : CirclePointIndex :=
  (2 ^ (logOrder - logSize) : Nat)

/-- The subgroup step is the corresponding power of two modulo the circle order. -/
theorem subgroupGen_eq (logSize : Nat) (h : logSize ≤ logOrder) :
    subgroupGen logSize h = ((2 ^ (logOrder - logSize) : Nat) : CirclePointIndex) := by rfl

/-- Interpret the canonical representative of an index as a multiple of the STWO generator. -/
def toPoint (i : CirclePointIndex) : Point :=
  i.val • Circle.generator

/-- Index interpretation uses the canonical natural representative. -/
theorem toPoint_def (i : CirclePointIndex) :
    toPoint i = i.val • Circle.generator := by rfl

/-- Index zero maps to the circle identity. -/
@[simp]
theorem toPoint_zero : toPoint 0 = 0 := by
  unfold toPoint
  simp

/-- The distinguished index maps to the STWO circle generator. -/
@[simp]
theorem toPoint_generator : toPoint CirclePointIndex.generator = Circle.generator := by
  change (1 : Nat) • Circle.generator = Circle.generator
  exact one_nsmul _

/-- Index one maps to the STWO circle generator. -/
@[simp]
theorem toPoint_one : toPoint 1 = Circle.generator := by
  simpa only [generator_eq] using toPoint_generator

/-- Index addition agrees with circle addition, including wraparound at the circle order. -/
@[simp]
theorem toPoint_add (i j : CirclePointIndex) : toPoint (i + j) = toPoint i + toPoint j := by
  simp only [toPoint_def, ZMod.val_add]
  simpa only [addOrderOf_generator, order, logOrder, add_nsmul] using
    mod_addOrderOf_nsmul Circle.generator (i.val + j.val)

/-- The additive homomorphism interpreting circle indices as points. -/
def toPointHom : CirclePointIndex →+ Point where
  toFun := toPoint
  map_zero' := toPoint_zero
  map_add' := toPoint_add

/-- The homomorphism uses the executable index interpretation. -/
@[simp]
theorem toPointHom_apply (i : CirclePointIndex) : toPointHom i = toPoint i := by rfl

/-- Different circle indices represent different points. -/
theorem toPoint_injective : Function.Injective toPoint := by
  intro i j hij
  apply ZMod.val_injective
  apply nsmul_injOn_Iio_addOrderOf (x := Circle.generator)
    (by simpa only [Set.mem_Iio, addOrderOf_generator] using i.val_lt)
    (by simpa only [Set.mem_Iio, addOrderOf_generator] using j.val_lt)
  simpa only [toPoint_def] using hij

/-- Equality of interpreted points is exactly equality of their indices. -/
@[simp]
theorem toPoint_inj {i j : CirclePointIndex} : toPoint i = toPoint j ↔ i = j :=
  toPoint_injective.eq_iff

/-- Interpreting an index preserves its additive order. -/
theorem addOrderOf_toPoint (i : CirclePointIndex) :
    addOrderOf (toPoint i) = addOrderOf i :=
  addOrderOf_injective toPointHom toPoint_injective i

/-- The subgroup step has the requested exact order, including log sizes zero and 31. -/
theorem addOrderOf_subgroupGen (n : Nat) (h : n ≤ logOrder) :
    addOrderOf (subgroupGen n h) = 2 ^ n := by
  rw [subgroupGen_eq, ZMod.addOrderOf_coe _ (by decide : order ≠ 0)]
  have hmul : order = 2 ^ n * 2 ^ (logOrder - n) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  have hdvd : 2 ^ (logOrder - n) ∣ order := by
    rw [hmul]
    exact dvd_mul_left _ _
  rw [Nat.gcd_eq_right hdvd, hmul, Nat.mul_div_cancel _ (pow_pos (by decide) _)]

/-- The subgroup step for size `2^n` is twice the step for size `2^(n + 1)`. -/
theorem subgroupGen_double (n : Nat) (h : n + 1 ≤ logOrder) :
    subgroupGen n (Nat.le_of_succ_le h) = 2 * subgroupGen (n + 1) h := by
  simp only [subgroupGen_eq, Nat.cast_pow, Nat.cast_ofNat]
  rw [show logOrder - n = (logOrder - (n + 1)) + 1 by omega, pow_succ']

/-- Negating an index conjugates its circle point. -/
@[simp]
theorem toPoint_neg (i : CirclePointIndex) : toPoint (-i) = -toPoint i :=
  map_neg toPointHom i

/-- Subtracting indices agrees with subtracting their circle points. -/
@[simp]
theorem toPoint_sub (i j : CirclePointIndex) : toPoint (i - j) = toPoint i - toPoint j :=
  map_sub toPointHom i j

/-- The subgroup generator for the trivial subgroup is zero modulo the circle order. -/
@[simp]
theorem subgroupGen_zero (h : 0 ≤ logOrder) : subgroupGen 0 h = 0 := by
  change ((2 ^ (logOrder - 0) : Nat) : ZMod order) = 0
  simp [order]

/-- The full-order subgroup generator is the distinguished generator index. -/
@[simp]
theorem subgroupGen_logOrder (h : logOrder ≤ logOrder) :
    subgroupGen logOrder h = generator := by
  simp [subgroupGen, generator]

end CirclePointIndex

/-- An indexing shape with a fixed additive step.
No relation between `stepSize` and `logSize` is required; a zero step is allowed.
`Coset.Valid` supplies the exact-order condition for distinctness and cardinality. -/
structure Coset where
  initialIndex : CirclePointIndex
  stepSize : CirclePointIndex
  logSize : Nat
  logSize_le_logOrder : logSize ≤ logOrder

namespace Coset

/-- Create a coset with STWO's subgroup step for `logSize`. -/
def new (initialIndex : CirclePointIndex) (logSize : Nat) (hlogSize : logSize ≤ logOrder) :
    Coset where
  initialIndex := initialIndex
  stepSize := CirclePointIndex.subgroupGen logSize hlogSize
  logSize := logSize
  logSize_le_logOrder := hlogSize

/-- The coset constructor preserves the initial index. -/
@[simp]
theorem new_initialIndex (i : CirclePointIndex) (n : Nat) (h : n ≤ logOrder) :
    (new i n h).initialIndex = i := by rfl

/-- The coset constructor uses the subgroup generator as its step. -/
@[simp]
theorem new_stepSize (i : CirclePointIndex) (n : Nat) (h : n ≤ logOrder) :
    (new i n h).stepSize = CirclePointIndex.subgroupGen n h := by rfl

/-- The coset constructor preserves the log size. -/
@[simp]
theorem new_logSize (i : CirclePointIndex) (n : Nat) (h : n ≤ logOrder) :
    (new i n h).logSize = n := by rfl

/-- The additive subgroup of size `2^logSize`. -/
def subgroup (logSize : Nat) (hlogSize : logSize ≤ logOrder) : Coset :=
  new 0 logSize hlogSize

/-- A subgroup is the coset starting at zero. -/
theorem subgroup_eq (n : Nat) (h : n ≤ logOrder) : subgroup n h = new 0 n h := by rfl

/-- The STWO coset `G_{2n} + <G_n>`. -/
def odds (logSize : Nat) (hlogSize : logSize + 1 ≤ logOrder) : Coset :=
  new (CirclePointIndex.subgroupGen (logSize + 1) hlogSize) logSize
    (Nat.le_trans (Nat.le_succ logSize) hlogSize)

/-- The odds coset starts at the next larger subgroup's generator. -/
theorem odds_eq (n : Nat) (h : n + 1 ≤ logOrder) :
    odds n h = new (CirclePointIndex.subgroupGen (n + 1) h) n
      (Nat.le_trans (Nat.le_succ n) h) := by rfl

/-- The STWO coset `G_{4n} + <G_n>`, whose conjugate completes `odds (logSize + 1)`. -/
def halfOdds (logSize : Nat) (hlogSize : logSize + 2 ≤ logOrder) : Coset :=
  new (CirclePointIndex.subgroupGen (logSize + 2) hlogSize) logSize
    (Nat.le_trans (Nat.le_add_right logSize 2) hlogSize)

/-- The half-odds coset starts two subgroup levels above its step. -/
theorem halfOdds_eq (n : Nat) (h : n + 2 ≤ logOrder) :
    halfOdds n h = new (CirclePointIndex.subgroupGen (n + 2) h) n
      (Nat.le_trans (Nat.le_add_right n 2) h) := by rfl

/-- Declared number of index positions, not necessarily the number of distinct points. -/
def size (c : Coset) : Nat :=
  2 ^ c.logSize

/-- A coset's size is two to its log size. -/
@[simp]
theorem size_eq (c : Coset) : c.size = 2 ^ c.logSize := by rfl

/-- The `i`th index in the coset order. -/
def indexAt (c : Coset) (i : Nat) : CirclePointIndex :=
  c.initialIndex + c.stepSize * (i : CirclePointIndex)

/-- Closed-form coset indexing, without recursive expansion of literal indices.
Lower priority lets the zero and conjugation lemmas simplify first. -/
@[simp low]
theorem indexAt_eq (c : Coset) (i : Nat) :
    c.indexAt i = c.initialIndex + c.stepSize * (i : CirclePointIndex) := by rfl

/-- The circle point at the `i`th coset index. -/
def pointAt (c : Coset) (i : Nat) : Point :=
  CirclePointIndex.toPoint (c.indexAt i)

/-- A coset point is the interpretation of its index. -/
theorem pointAt_def (c : Coset) (i : Nat) :
    c.pointAt i = CirclePointIndex.toPoint (c.indexAt i) := by rfl

/-- The step has exactly as many distinct multiples as the declared coset size. -/
def Valid (c : Coset) : Prop := addOrderOf c.stepSize = c.size

/-- Validity is an exact-order condition on the step, independent of the initial index. -/
theorem valid_iff (c : Coset) : c.Valid ↔ addOrderOf c.stepSize = c.size := by rfl

/-- The standard constructor uses a step of the requested order. -/
theorem new_valid (i : CirclePointIndex) (n : Nat) (h : n ≤ logOrder) :
    (new i n h).Valid := by
  rw [valid_iff, new_stepSize, size_eq, new_logSize]
  exact CirclePointIndex.addOrderOf_subgroupGen n h

/-- The subgroup constructor has a step of the declared order. -/
theorem subgroup_valid (n : Nat) (h : n ≤ logOrder) : (subgroup n h).Valid := by
  rw [subgroup_eq]
  exact new_valid _ _ _

/-- The odds constructor has a step of the declared order. -/
theorem odds_valid (n : Nat) (h : n + 1 ≤ logOrder) : (odds n h).Valid := by
  rw [odds_eq]
  exact new_valid _ _ _

/-- The half-odds constructor has a step of the declared order. -/
theorem halfOdds_valid (n : Nat) (h : n + 2 ≤ logOrder) : (halfOdds n h).Valid := by
  rw [halfOdds_eq]
  exact new_valid _ _ _

/-- Valid cosets enumerate distinct indices within their declared size. -/
theorem indexAt_injective (c : Coset) (hc : c.Valid) :
    Function.Injective (fun i : Fin c.size => c.indexAt i.val) := by
  intro i j hij
  apply Fin.ext
  have horder := (valid_iff c).mp hc
  apply nsmul_injOn_Iio_addOrderOf (x := c.stepSize)
    (by simpa only [Set.mem_Iio, horder] using i.isLt)
    (by simpa only [Set.mem_Iio, horder] using j.isLt)
  simpa only [indexAt_eq, add_right_inj, nsmul_eq_mul, mul_comm] using hij

/-- Valid cosets enumerate distinct circle points within their declared size. -/
theorem pointAt_injective (c : Coset) (hc : c.Valid) :
    Function.Injective (fun i : Fin c.size => c.pointAt i.val) := by
  intro i j hij
  apply c.indexAt_injective hc
  apply CirclePointIndex.toPoint_injective
  simpa only [pointAt_def] using hij

/-- The bounded index range of a valid coset has its declared cardinality. -/
theorem card_range_indexAt (c : Coset) (hc : c.Valid) :
    Nat.card (Set.range (fun i : Fin c.size => c.indexAt i.val)) = c.size := by
  simpa only [Nat.card_fin] using Nat.card_range_of_injective (c.indexAt_injective hc)

/-- The bounded point range of a valid coset has its declared cardinality. -/
theorem card_range_pointAt (c : Coset) (hc : c.Valid) :
    Nat.card (Set.range (fun i : Fin c.size => c.pointAt i.val)) = c.size := by
  simpa only [Nat.card_fin] using Nat.card_range_of_injective (c.pointAt_injective hc)

/-- The conjugate coset `-initial - <step>`. -/
def conjugate (c : Coset) : Coset where
  initialIndex := -c.initialIndex
  stepSize := -c.stepSize
  logSize := c.logSize
  logSize_le_logOrder := c.logSize_le_logOrder

/-- The first coset index is its initial index. -/
@[simp]
theorem indexAt_zero (c : Coset) : c.indexAt 0 = c.initialIndex := by
  simp [indexAt]

/-- Successive coset indices differ by the fixed step size. -/
theorem indexAt_succ (c : Coset) (i : Nat) :
    c.indexAt (i + 1) = c.indexAt i + c.stepSize := by
  simp [indexAt, Nat.cast_add, Nat.cast_one]
  ring

/-- Conjugation preserves the coset log size. -/
@[simp]
theorem conjugate_logSize (c : Coset) : c.conjugate.logSize = c.logSize := by rfl

/-- The conjugate coset starts at the negated initial index. -/
@[simp]
theorem conjugate_initialIndex (c : Coset) :
    c.conjugate.initialIndex = -c.initialIndex := by rfl

/-- The conjugate coset uses the negated step size. -/
@[simp]
theorem conjugate_stepSize (c : Coset) : c.conjugate.stepSize = -c.stepSize := by rfl

/-- Conjugation preserves the exact-order condition. -/
@[simp]
theorem conjugate_valid_iff (c : Coset) : c.conjugate.Valid ↔ c.Valid := by
  simp only [valid_iff, conjugate_stepSize, addOrderOf_neg, size_eq, conjugate_logSize]

/-- Each conjugate-coset index is the negation of the corresponding original index. -/
@[simp]
theorem conjugate_indexAt (c : Coset) (i : Nat) :
    c.conjugate.indexAt i = -c.indexAt i := by
  simp [indexAt, conjugate]
  ring

end Coset

/-- A domain indexing shape: a half coset followed by its conjugate.
The halves need not be disjoint, and either half may contain repeated points.
`CircleDomain.Valid` gives the conditions for distinctness and cardinality. -/
structure CircleDomain where
  halfCoset : Coset

namespace CircleDomain

/-- Construct a circle domain from the half coset. -/
def new (halfCoset : Coset) : CircleDomain where
  halfCoset := halfCoset

/-- The domain constructor preserves its half coset. -/
@[simp]
theorem new_halfCoset (c : Coset) : (new c).halfCoset = c := by rfl

/-- Domain log size. A domain contains a half coset and its conjugate. -/
def logSize (D : CircleDomain) : Nat :=
  D.halfCoset.logSize + 1

/-- A domain's log size is one more than its half coset's log size. -/
@[simp low]
theorem logSize_eq (D : CircleDomain) : D.logSize = D.halfCoset.logSize + 1 := by rfl

/-- Declared number of index positions, not necessarily the number of distinct points. -/
def size (D : CircleDomain) : Nat :=
  2 ^ D.logSize

/-- A domain's size is two to its log size. -/
theorem size_eq (D : CircleDomain) : D.size = 2 ^ D.logSize := by rfl

/-- The `i`th domain index: first the half coset, then the conjugate coset. -/
def indexAt (D : CircleDomain) (i : Nat) : CirclePointIndex :=
  if i < D.halfCoset.size then
    D.halfCoset.indexAt i
  else
    D.halfCoset.conjugate.indexAt (i - D.halfCoset.size)

/-- Domain indexing splits at the half-coset size. -/
theorem indexAt_def (D : CircleDomain) (i : Nat) :
    D.indexAt i = if i < D.halfCoset.size then D.halfCoset.indexAt i
      else D.halfCoset.conjugate.indexAt (i - D.halfCoset.size) := by rfl

/-- The circle point at the `i`th domain index. -/
def pointAt (D : CircleDomain) (i : Nat) : Point :=
  CirclePointIndex.toPoint (D.indexAt i)

/-- A domain point is the interpretation of its index. -/
theorem pointAt_def (D : CircleDomain) (i : Nat) :
    D.pointAt i = CirclePointIndex.toPoint (D.indexAt i) := by rfl

/-- A circle domain has twice as many indices as its half coset. -/
@[simp low]
theorem size_eq_two_mul_halfSize (D : CircleDomain) :
    D.size = 2 * D.halfCoset.size := by
  simp [size, logSize, Coset.size, pow_succ, Nat.mul_comm]

/-- Indices in the first half of a circle domain come from its half coset. -/
@[simp]
theorem indexAt_left (D : CircleDomain) (i : Nat) (hi : i < D.halfCoset.size) :
    D.indexAt i = D.halfCoset.indexAt i := by
  rw [indexAt_def, ite_eq_left hi]

/-- Indices at or beyond the half-coset size come from the conjugate half. -/
@[simp]
theorem indexAt_of_le (D : CircleDomain) (i : Nat) (hi : D.halfCoset.size ≤ i) :
    D.indexAt i = -D.halfCoset.indexAt (i - D.halfCoset.size) := by
  rw [indexAt_def, ite_eq_right (Nat.not_lt.mpr hi), Coset.conjugate_indexAt]

/-- Indices in the second half come from the negated half coset. -/
@[simp]
theorem indexAt_right (D : CircleDomain) (i : Nat) :
    D.indexAt (D.halfCoset.size + i) = -D.halfCoset.indexAt i := by
  rw [indexAt_of_le D _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The half coset has exact step order and shares no bounded index with its conjugate. -/
def Valid (D : CircleDomain) : Prop :=
  D.halfCoset.Valid ∧ ∀ i j : Fin D.halfCoset.size,
    D.halfCoset.indexAt i.val ≠ -D.halfCoset.indexAt j.val

/-- Domain validity separates exact order within each half from disjointness across halves. -/
theorem valid_iff (D : CircleDomain) : D.Valid ↔ D.halfCoset.Valid ∧
    ∀ i j : Fin D.halfCoset.size, D.halfCoset.indexAt i.val ≠ -D.halfCoset.indexAt j.val :=
  Iff.rfl

/-- A valid domain visits each bounded index only once. -/
theorem indexAt_injective (D : CircleDomain) (hD : D.Valid) :
    Function.Injective (fun i : Fin D.size => D.indexAt i.val) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hs := size_eq_two_mul_halfSize D
  change D.indexAt i.val = D.indexAt j.val at hij
  have inj := D.halfCoset.indexAt_injective hD.1
  apply Fin.ext
  by_cases il : i.val < D.halfCoset.size <;> by_cases jl : j.val < D.halfCoset.size
  · rw [indexAt_left _ _ il, indexAt_left _ _ jl] at hij
    exact congrArg (Fin.val (n := D.halfCoset.size)) (inj (a₁ := ⟨_, il⟩) (a₂ := ⟨_, jl⟩) hij)
  · rw [indexAt_left _ _ il, indexAt_of_le _ _ (by omega)] at hij
    exact (hD.2 ⟨_, il⟩ ⟨_, by omega⟩ hij).elim
  · rw [indexAt_of_le _ _ (by omega : D.halfCoset.size ≤ i.val), indexAt_left _ _ jl] at hij
    exact (hD.2 ⟨_, jl⟩ ⟨_, by omega⟩ hij.symm).elim
  · rw [indexAt_of_le _ _ (by omega : D.halfCoset.size ≤ i.val),
      indexAt_of_le _ _ (by omega : D.halfCoset.size ≤ j.val), neg_inj] at hij
    have he := congrArg Fin.val (inj
      (a₁ := ⟨i.val - D.halfCoset.size, by omega⟩)
      (a₂ := ⟨j.val - D.halfCoset.size, by omega⟩) hij)
    change i.val - D.halfCoset.size = j.val - D.halfCoset.size at he
    omega

/-- A valid domain visits each bounded circle point only once. -/
theorem pointAt_injective (D : CircleDomain) (hD : D.Valid) :
    Function.Injective (fun i : Fin D.size => D.pointAt i.val) :=
  CirclePointIndex.toPoint_injective.comp (D.indexAt_injective hD)

/-- The bounded index range of a valid domain has its declared cardinality. -/
theorem card_range_indexAt (D : CircleDomain) (hD : D.Valid) :
    Nat.card (Set.range (fun i : Fin D.size => D.indexAt i.val)) = D.size := by
  simpa only [Nat.card_fin] using Nat.card_range_of_injective (D.indexAt_injective hD)

/-- The bounded point range of a valid domain has its declared cardinality. -/
theorem card_range_pointAt (D : CircleDomain) (hD : D.Valid) :
    Nat.card (Set.range (fun i : Fin D.size => D.pointAt i.val)) = D.size := by
  simpa only [Nat.card_fin] using Nat.card_range_of_injective (D.pointAt_injective hD)

end CircleDomain

/-- A canonical STWO coset `G_{2n} + <G_n>` for `1 ≤ logSize < logOrder`. -/
structure CanonicCoset where
  logSize : Nat
  one_le_logSize : 1 ≤ logSize
  logSize_succ_le_logOrder : logSize + 1 ≤ logOrder

namespace CanonicCoset

/-- The full canonical coset `G_{2n} + <G_n>`. -/
def coset (c : CanonicCoset) : Coset :=
  Coset.odds c.logSize c.logSize_succ_le_logOrder

/-- A canonical coset is the odds coset at its log size. -/
theorem coset_eq (c : CanonicCoset) :
    c.coset = Coset.odds c.logSize c.logSize_succ_le_logOrder := by rfl

/-- The half coset used to form the canonical circle domain. -/
def halfCoset (c : CanonicCoset) : Coset :=
  Coset.halfOdds (c.logSize - 1) (by
    have hEq : c.logSize - 1 + 2 = c.logSize + 1 := by
      have hOne : 1 ≤ c.logSize := c.one_le_logSize
      omega
    rw [hEq]
    exact c.logSize_succ_le_logOrder)

/-- The canonical half coset is the half-odds coset one log size below. -/
theorem halfCoset_eq (c : CanonicCoset) :
    c.halfCoset = Coset.halfOdds (c.logSize - 1) (by
      have hOne := c.one_le_logSize
      have hBound := c.logSize_succ_le_logOrder
      omega) := by rfl

/-- The full canonical coset has a step of the declared order. -/
theorem coset_valid (c : CanonicCoset) : c.coset.Valid := by
  rw [coset_eq]
  exact Coset.odds_valid _ _

/-- The canonical half coset has a step of the declared order. -/
theorem halfCoset_valid (c : CanonicCoset) : c.halfCoset.Valid := by
  rw [halfCoset_eq]
  exact Coset.halfOdds_valid _ _

/-- The canonical circle domain with the same log size. -/
def circleDomain (c : CanonicCoset) : CircleDomain :=
  CircleDomain.new c.halfCoset

/-- The canonical domain is built from the canonical half coset. -/
theorem circleDomain_eq (c : CanonicCoset) :
    c.circleDomain = CircleDomain.new c.halfCoset := by rfl

/-- The canonical circle domain preserves the canonical coset log size. -/
@[simp]
theorem circleDomain_logSize (c : CanonicCoset) : c.circleDomain.logSize = c.logSize := by
  unfold circleDomain CircleDomain.new CircleDomain.logSize halfCoset Coset.halfOdds Coset.new
  dsimp
  have hOne : 1 ≤ c.logSize := c.one_le_logSize
  omega

/-- The canonical circle domain has `2^logSize` indices. -/
@[simp]
theorem circleDomain_size (c : CanonicCoset) : c.circleDomain.size = 2 ^ c.logSize := by
  rw [CircleDomain.size_eq, circleDomain_logSize]

/-- The full canonical coset advances by twice its initial index. -/
private theorem step_eq (c : CanonicCoset) : c.coset.stepSize = 2 * c.coset.initialIndex :=
  CirclePointIndex.subgroupGen_double c.logSize c.logSize_succ_le_logOrder

/-- The half coset starts at the full coset’s initial index and takes double steps. -/
private theorem half_parameters (c : CanonicCoset) :
    c.halfCoset.initialIndex = c.coset.initialIndex ∧
      c.halfCoset.stepSize = 2 * c.coset.stepSize := by
  obtain ⟨n, hn, hb⟩ := c
  cases n with
  | zero => omega
  | succ n => exact ⟨rfl, CirclePointIndex.subgroupGen_double n (by omega)⟩

/-- The full canonical coset has twice as many positions as the half coset. -/
theorem coset_size_eq_two_mul_halfSize (c : CanonicCoset) :
    c.coset.size = 2 * c.halfCoset.size := by
  calc
    c.coset.size = c.circleDomain.size := (circleDomain_size c).symm
    _ = _ := CircleDomain.size_eq_two_mul_halfSize _

/-- Half-coset position `i` visits full-coset position `2 * i`. -/
private theorem half_indexAt (c : CanonicCoset) (i : Nat) :
    c.halfCoset.indexAt i = c.coset.indexAt (2 * i) := by
  simp only [Coset.indexAt_eq, (half_parameters c).1, (half_parameters c).2,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Conjugating the half coset visits the odd full-coset positions in descending order. -/
private theorem neg_half_indexAt (c : CanonicCoset) (i : Fin c.halfCoset.size) :
    -c.halfCoset.indexAt i.val = c.coset.indexAt (c.coset.size - (2 * i.val + 1)) := by
  have hi := i.isLt
  have hs := coset_size_eq_two_mul_halfSize c
  have hz := addOrderOf_nsmul_eq_zero c.coset.stepSize
  rw [show addOrderOf c.coset.stepSize = c.coset.size from c.coset_valid, nsmul_eq_mul,
    mul_comm] at hz
  rw [half_indexAt, Coset.indexAt_eq, Coset.indexAt_eq, Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_sub, hz, step_eq]
  ring

/-- The first half of the canonical domain visits the even full-coset positions in
ascending order. -/
theorem circleDomain_indexAt_left (c : CanonicCoset) (i : Nat) (hi : i < c.halfCoset.size) :
    c.circleDomain.indexAt i = c.coset.indexAt (2 * i) :=
  (CircleDomain.indexAt_left _ _ hi).trans (half_indexAt c i)

/-- The conjugate half of the canonical domain visits the odd full-coset positions in
descending order. -/
theorem circleDomain_indexAt_right (c : CanonicCoset) (i : Nat) (hi : i < c.halfCoset.size) :
    c.circleDomain.indexAt (c.halfCoset.size + i) =
      c.coset.indexAt (c.coset.size - (2 * i + 1)) :=
  (CircleDomain.indexAt_right _ _).trans (neg_half_indexAt c ⟨i, hi⟩)

/-- The canonical half coset and its conjugate occupy disjoint full-coset positions. -/
theorem circleDomain_valid (c : CanonicCoset) : c.circleDomain.Valid := by
  refine ⟨c.halfCoset_valid, ?_⟩
  change ∀ i j : Fin c.halfCoset.size, c.halfCoset.indexAt i.val ≠ -c.halfCoset.indexAt j.val
  intro i j hij
  rw [half_indexAt, neg_half_indexAt] at hij
  have hs := coset_size_eq_two_mul_halfSize c
  have hi := i.isLt
  have hj := j.isLt
  have he := congrArg Fin.val (c.coset.indexAt_injective c.coset_valid
    (a₁ := ⟨2 * i.val, by omega⟩) (a₂ := ⟨c.coset.size - (2 * j.val + 1), by omega⟩) hij)
  change 2 * i.val = c.coset.size - (2 * j.val + 1) at he
  omega

/-- Traversing the canonical domain covers exactly the bounded full-coset indices. -/
theorem range_circleDomain_indexAt (c : CanonicCoset) :
    Set.range (fun i : Fin c.circleDomain.size => c.circleDomain.indexAt i.val) =
      Set.range (fun i : Fin c.coset.size => c.coset.indexAt i.val) := by
  have hs := coset_size_eq_two_mul_halfSize c
  have hd : c.circleDomain.size = 2 * c.halfCoset.size := CircleDomain.size_eq_two_mul_halfSize _
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    by_cases h : i.val < c.halfCoset.size
    · exact ⟨⟨_, by omega⟩, (c.circleDomain_indexAt_left _ h).symm⟩
    · let j : Fin c.halfCoset.size := ⟨i.val - c.halfCoset.size, by omega⟩
      have he : c.halfCoset.size + j.val = i.val := by dsimp [j]; omega
      exact ⟨⟨_, by have hj := j.isLt; omega⟩,
        (c.circleDomain_indexAt_right _ j.isLt).symm.trans (congrArg _ he)⟩
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    by_cases h : i.val % 2 = 0
    · refine ⟨⟨i.val / 2, by omega⟩, ?_⟩
      exact (c.circleDomain_indexAt_left (i.val / 2) (by omega)).trans
        (congrArg c.coset.indexAt (by omega))
    · let j : Fin c.halfCoset.size := ⟨(c.coset.size - 1 - i.val) / 2, by omega⟩
      have he : c.coset.size - (2 * j.val + 1) = i.val := by dsimp [j]; omega
      exact ⟨⟨_, by have hj := j.isLt; omega⟩,
        (c.circleDomain_indexAt_right _ j.isLt).trans (congrArg _ he)⟩

/-- The canonical domain and its full coset enumerate the same circle points. -/
theorem range_circleDomain_pointAt (c : CanonicCoset) :
    Set.range (fun i : Fin c.circleDomain.size => c.circleDomain.pointAt i.val) =
      Set.range (fun i : Fin c.coset.size => c.coset.pointAt i.val) := by
  simpa only [← Set.range_comp, Function.comp_def, CircleDomain.pointAt_def, Coset.pointAt_def]
    using congrArg (Set.image CirclePointIndex.toPoint) c.range_circleDomain_indexAt

/-- Each point of the full canonical coset occurs at a unique bounded domain position. -/
theorem existsUnique_circleDomain_pointAt (c : CanonicCoset) (j : Fin c.coset.size) :
    ∃! i : Fin c.circleDomain.size, c.circleDomain.pointAt i.val = c.coset.pointAt j.val := by
  have hj : c.coset.pointAt j.val ∈ Set.range (fun i : Fin c.circleDomain.size =>
      c.circleDomain.pointAt i.val) := by
    rw [c.range_circleDomain_pointAt]
    exact ⟨j, rfl⟩
  obtain ⟨i, hi⟩ := hj
  exact ⟨i, hi, fun _ hk =>
    c.circleDomain.pointAt_injective c.circleDomain_valid (hk.trans hi.symm)⟩

end CanonicCoset

end Circle
end Mersenne31
