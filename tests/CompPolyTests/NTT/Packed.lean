/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregor Mitscha-Baude
-/
module

public import CompPoly.Univariate.NTTFast.Packed.CosetLdeCorrectness
public import CompPoly.Univariate.NTTFast.Packed.Instances
public import CompPoly.Univariate.NTT.BabyBear
public import CompPoly.Univariate.NTT.KoalaBear

/-! # Packed transforms over KoalaBear and BabyBear

The packed transform is generic over `Mont32Field p`; these checks run its compiled KoalaBear and
BabyBear instances. Small sizes are compared with the DFT specification, covering the scalar
leaf and the fused final layers; `2 ^ 15` points exercise the column-parallel path, against the
sequential leaf and through a round trip. The batched coset LDE is compared with its specification
at blowup `2` on a `2 ^ 5 × 3` matrix. `2 ^ 8 × 17` and `2 ^ 9 × 17` matrices are compared with
an independent inverse-DFT oracle, which also agrees with the specification on `2 ^ 5 × 3`.
The packed words go through the inline C of the `ByteArray` word accessors, so the checks run
compiled, in `lake exe CompPolyNativeSmoke`.
-/

public section
namespace CompPolyTests.NTT.Packed

open CompPoly CompPoly.CPolynomial
open Montgomery.Native32 (Mont32Field FastField)
open CompPoly.CPolynomial.NTTFast.Packed (Plan PackedNTT LdePlan PackedCosetLde ldeSpec)
open CompPoly.PackedRepr (encode)

/-- A deterministic input of `n` elements. -/
def input (p : ℕ) [Mont32Field p] (n : ℕ) : Array (FastField p) :=
  Array.ofFn fun i : Fin n ↦ ((i.val * 7919 + 13) ^ 3 : ℕ)

theorem hu {n : ℕ} (h : n ≤ 27) : 4 * 2 ^ n < USize.size := by
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  have := USize.le_size
  omega

/-- Forward and inverse packed transforms agree with the specification. -/
def agreesWithSpec (p : ℕ) [Mont32Field p] [PackedNTT p] (D : NTT.Domain (FastField p))
    (h32 : D.logN ≤ 32) (hu : 4 * D.n < USize.size) : Bool :=
  let P := Plan.ofDomain D h32 hu
  let a := input p D.n
  P.forwardPacked (encode a) == encode (NTT.Forward.forwardSpec D a) &&
    P.inversePacked (encode a) == encode (NTT.Inverse.inverseSpec D a)

/-- The column-parallel transform agrees with the sequential one and inverts. -/
def parallelAgrees (p : ℕ) [Mont32Field p] [PackedNTT p] (D : NTT.Domain (FastField p))
    (h32 : D.logN ≤ 32) (hu : 4 * D.n < USize.size) : Bool :=
  let P := Plan.ofDomain D h32 hu
  let a := encode (input p D.n)
  let y := P.forwardPacked a true
  y == P.forwardPacked a false && P.inversePacked y true == a

/-- The batched coset LDE of a `2 ^ (D.logN - 1) × w` matrix with blowup `2`, given whole and in
four chunks of rows, agrees with `expected`. -/
def ldeAgreesWith (p : ℕ) [Mont32Field p] [PackedCosetLde p] (D : NTT.Domain (FastField p))
    (w : ℕ) (hb : 1 ≤ D.logN) (h32 : D.logN ≤ 32) (hu : 4 * D.n < USize.size)
    (expected : LdePlan p → Array (FastField p) → Array (FastField p)) : Bool :=
  let P := LdePlan.ofDomain D 1 hb 3 h32 hu
  let M := input p (2 ^ P.logH * w)
  [0, 2].all fun k ↦ CPolynomial.NTTFast.Packed.Native.joinRows
    (P.cosetLde w (CPolynomial.NTTFast.Packed.Native.rowChunks M w P.logH k)) ==
      encode (expected P M)

/-- The specification, evaluated directly. It interpolates a column for every entry, so it is
only fast enough for small matrices. -/
def ldeAgrees (p : ℕ) [Mont32Field p] [PackedCosetLde p] (D : NTT.Domain (FastField p)) (w : ℕ)
    (hb : 1 ≤ D.logN) (h32 : D.logN ≤ 32) (hu : 4 * D.n < USize.size) : Bool :=
  ldeAgreesWith p D w hb h32 hu fun P M ↦ ldeSpec P w M

/-- An independent oracle for `ldeSpec`: each column's coefficients by one inverse DFT on the
subgroup of order `h`, then Horner evaluation at `shift · ω ^ bitrev r`. -/
def ldeOracle {p : ℕ} [Mont32Field p] (w : ℕ) (P : LdePlan p) (M : Array (FastField p)) :
    Array (FastField p) :=
  let h := 2 ^ P.logH
  let ωInv := (P.domain.omega ^ 2 ^ P.bits)⁻¹
  let hInv := ((h : ℕ) : FastField p)⁻¹
  let coeffs := (Array.range w).map fun j ↦ (Array.range h).map fun i ↦
    hInv * (Array.range h).foldl (fun acc r ↦ acc + M.getD (r * w + j) 0 * ωInv ^ (i * r % h)) 0
  Array.ofFn (n := 2 ^ P.domain.logN * w) fun k ↦
    let x := P.shift * P.domain.omega ^ NTT.Transform.bitRevNat P.domain.logN (k.val / w)
    (coeffs.getD (k.val % w) #[]).foldr (fun c acc ↦ acc * x + c) 0

def koalaBear (logN : ℕ) (h : logN ≤ KoalaBear.twoAdicity) : NTT.Domain KoalaBear.Fast.Field :=
  NTT.KoalaBear.fastDomainOfLogN logN h

def babyBear (logN : ℕ) (h : logN ≤ BabyBear.twoAdicity) : NTT.Domain BabyBear.Fast.Field :=
  NTT.BabyBear.fastDomainOfLogN logN h

/-- Check the KoalaBear and BabyBear packed transforms. -/
def run : IO Unit := do
  let check (name : String) (ok : Bool) : IO Unit :=
    unless ok do throw <| IO.userError s!"packed NTT mismatch: {name}"
  let words := encode (R := UInt32) #[42]
  check "out-of-range packed word indices"
    (NTTFast.Packed.Native.readAt words (USize.size / 4).toUSize 0 == 0 &&
      NTTFast.Packed.Native.read words USize.size == 0 &&
      NTTFast.Packed.Native.write words USize.size 99 == words)
  check "KoalaBear 2^3" (agreesWithSpec _ (koalaBear 3 (by decide)) (by decide) (hu (by decide)))
  check "KoalaBear 2^8" (agreesWithSpec _ (koalaBear 8 (by decide)) (by decide) (hu (by decide)))
  check "KoalaBear 2^9" (agreesWithSpec _ (koalaBear 9 (by decide)) (by decide) (hu (by decide)))
  check "KoalaBear 2^15"
    (parallelAgrees _ (koalaBear 15 (by decide)) (by decide) (hu (by decide)))
  check "BabyBear 2^3" (agreesWithSpec _ (babyBear 3 (by decide)) (by decide) (hu (by decide)))
  check "BabyBear 2^8" (agreesWithSpec _ (babyBear 8 (by decide)) (by decide) (hu (by decide)))
  check "BabyBear 2^9" (agreesWithSpec _ (babyBear 9 (by decide)) (by decide) (hu (by decide)))
  check "BabyBear 2^15"
    (parallelAgrees _ (babyBear 15 (by decide)) (by decide) (hu (by decide)))
  check "KoalaBear LDE 2^5 × 3, oracle"
    (ldeAgreesWith _ (koalaBear 6 (by decide)) 3 (by decide) (by decide) (hu (by decide))
      (ldeOracle 3))
  check "KoalaBear LDE 2^5 × 3"
    (ldeAgrees _ (koalaBear 6 (by decide)) 3 (by decide) (by decide) (hu (by decide)))
  check "BabyBear LDE 2^5 × 3"
    (ldeAgrees _ (babyBear 6 (by decide)) 3 (by decide) (by decide) (hu (by decide)))
  -- Even and odd heights of at least `2 ^ 8` rows and a width above eight reach the tiled
  -- transposes, the eight-word kernels and the last-half stages.
  check "KoalaBear LDE 2^8 × 17"
    (ldeAgreesWith _ (koalaBear 9 (by decide)) 17 (by decide) (by decide) (hu (by decide))
      (ldeOracle 17))
  check "KoalaBear LDE 2^9 × 17"
    (ldeAgreesWith _ (koalaBear 10 (by decide)) 17 (by decide) (by decide) (hu (by decide))
      (ldeOracle 17))
  check "BabyBear LDE 2^9 × 17"
    (ldeAgreesWith _ (babyBear 10 (by decide)) 17 (by decide) (by decide) (hu (by decide))
      (ldeOracle 17))
  IO.println "packed NTT: KoalaBear and BabyBear checks passed"

end CompPolyTests.NTT.Packed
