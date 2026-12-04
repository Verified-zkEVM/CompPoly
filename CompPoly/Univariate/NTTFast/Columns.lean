/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregor Mitscha-Baude
-/
module

public import CompPoly.Univariate.NTTFast.Parallel

/-! # The column-parallel transform on field arrays

A transform of `2 ^ logN` coefficients is viewed as sixteen rows of `M = 2 ^ (logN - 4)`
columns. Its top four layers act independently on every column: `columnTask` runs the two top
radix-four passes on a column range of the sixteen rows, with the matching twiddle columns, and
`leafPasses` runs the remaining layers on one row. These field-array functions are the model
that the packed column transform (`Packed/Columns.lean`) is proved against.
-/

@[expose] public section
namespace CompPoly.CPolynomial.NTTFast.Columns

variable {α R : Type*}

/-- Copy entries `k, …, cnt - 1` of a range of `src` into a range of `dst`. -/
def copyGo (src : @& Array α) (si di cnt k : USize) (dst : Array α)
    (_hk : k ≤ cnt) (hs : si.toNat + cnt.toNat ≤ src.size) (hd : di.toNat + cnt.toNat ≤ dst.size)
    (hu : src.size < USize.size ∧ dst.size < USize.size) : Array α :=
  if hlt : k < cnt then
    have hsize : (2 : Nat) ^ System.Platform.numBits = USize.size := rfl
    have hkn : k.toNat < cnt.toNat := hlt
    have hcs := cnt.toNat_lt_size
    have hds := di.toNat_lt_size
    have ha : (si + k).toNat = si.toNat + k.toNat := by
      rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hb : (di + k).toNat = di.toNat + k.toNat := by
      rw [USize.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hk1 : (k + 1).toNat = k.toNat + 1 := Plan.usize_add_one k (by omega)
    copyGo src si di cnt (k + 1) (dst.uset (di + k) (src.uget (si + k) (by omega)) (by omega))
      (by rw [USize.le_iff_toNat_le, hk1]; omega) hs
      (by simp only [Array.size_uset]; exact hd) (by simp only [Array.size_uset]; exact hu)
  else dst
termination_by cnt.toNat - k.toNat
decreasing_by
  have : k.toNat < cnt.toNat := hlt
  have : (k + 1).toNat = k.toNat + 1 := Plan.usize_add_one k (by
    have := cnt.toNat_lt_size; omega)
  omega

/-- Copy `cnt` entries of `src` from `si` into `dst` from `di`; out-of-range copies do nothing. -/
def copyRange (src : @& Array α) (si : Nat) (dst : Array α) (di cnt : Nat) : Array α :=
  if h : si + cnt ≤ src.size ∧ di + cnt ≤ dst.size ∧ src.size < USize.size ∧
      dst.size < USize.size then
    copyGo src (USize.ofNatLT si (by omega)) (USize.ofNatLT di (by omega))
      (USize.ofNatLT cnt (by omega)) 0 dst (by simp only [USize.zero_le])
      (by simp only [USize.toNat_ofNatLT]; omega) (by simp only [USize.toNat_ofNatLT]; omega)
      ⟨h.2.2.1, h.2.2.2⟩
  else dst

/-- The number of column tasks: sixteen, but at least 256 columns each. Narrower columns keep a
task's rows and gathered twiddles in L2 at every worker count. -/
def columnCount (logN : Nat) : Nat := 2 ^ min 4 (logN - 12)

/-- Rows `0, …, r - 1` of a matrix with rows of length `M`, restricted to the columns
`j0, …, j0 + cs - 1`, as a row-major `r × cs` array. -/
def gatherRows [Zero α] (src : @& Array α) (M j0 cs r : Nat) : Array α :=
  (List.range r).foldl (fun acc k ↦ copyRange src (k * M + j0) acc (k * cs) cs)
    (Array.replicate (r * cs) 0)

/-- The top two radix-four passes of a `16 × M` transform on columns `j0, …, j0 + cs - 1`. -/
@[specialize] def columnPasses [Field R] [DecidableEq R] (a : Array R)
    (tw : @& Array (Array R)) (logN M cs j0 : Nat) : Array R :=
  let a := Plan.stageBlocksDIF (gatherRows (tw.getD (logN - 1) #[]) M j0 cs 8)
    (gatherRows (tw.getD (logN - 2) #[]) M j0 cs 4) (16 * cs) (4 * cs) 1 0 a
  Plan.stageBlocksDIF (gatherRows (tw.getD (logN - 3) #[]) M j0 cs 2)
    (gatherRows (tw.getD (logN - 4) #[]) M j0 cs 1) (4 * cs) cs 4 0 a

/-- The top two radix-four passes of a `16 × M` transform on columns `j0, …, j0 + cs - 1`. -/
@[specialize] def columnTask [Field R] [DecidableEq R] (x : @& Array R)
    (tw : @& Array (Array R)) (logN M cs j0 : Nat) : Array R :=
  columnPasses (gatherRows x M j0 cs 16) tw logN M cs j0

/-- The final radix-two layer of an odd-size transform: butterflies on adjacent pairs. -/
@[inline] def lastPair [Field R] (tw0 : Array R) (a : Array R) : Array R :=
  Plan.butterflyDIFBlocks tw0 2 1 (a.size / 2) 0 a

/-- The leaf's remaining layers: radix-four passes, then the radix-two layer of an odd size. -/
@[specialize] def leafPasses [Field R] [DecidableEq R] (tw : @& Array (Array R))
    (rest : List Nat) (odd : Bool) (a : Array R) : Array R :=
  let a := Parallel.runPasses tw rest a
  if odd then lastPair (tw.getD 0 #[]) a else a

end CompPoly.CPolynomial.NTTFast.Columns
