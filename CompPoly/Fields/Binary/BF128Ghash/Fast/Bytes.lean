/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import CompPoly.Fields.Binary.BF128Ghash.Bytes
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Basic

/-!
# Serialization of the fast GHASH carrier

A `FastBF128Ghash` element encodes as its polynomial-basis word, `lo` in the low 64 bits,
in sixteen little-endian bytes. This is the encoding of `ConcreteBF128Ghash`:
`toList_toBytes_toConcrete` and `toByteArray_toConcrete` state that the two carriers encode
the same element identically. The stored limbs are the emitted word, so the encoding needs no
conversion beyond reading the limbs.
-/

public section

namespace BF128Ghash.Fast.FastBF128Ghash

open CompPoly

instance : CanonicalNat FastBF128Ghash :=
  CanonicalNat.ofBitVec toBitVec ofBitVec ofBitVec_toBitVec toBitVec_ofBitVec

instance : ByteCodec FastBF128Ghash := ByteCodec.ofCanonicalNat _

@[simp] theorem canonicalNat_bound : CanonicalNat.bound FastBF128Ghash = 2 ^ 128 := by rfl

@[simp] theorem canonicalNat_toNat (v : FastBF128Ghash) : CanonicalNat.toNat v = v.toNat :=
  toNat_toBitVec v

@[simp] theorem byteCodec_width : ByteCodec.width FastBF128Ghash = 16 := by
  show Bytes.bytesFor (2 ^ 128) = 16
  rw [Bytes.bytesFor_two_pow (by norm_num)]

/-- The fast carrier and the specification field encode the same element identically.

Stated on the byte lists, as `ConcreteBinaryTower.Fast.FastBT128.toList_toBytes_toConcrete`
is: each codec's width is rewritten to `16` through its own width lemma, so the kernel never
evaluates `Bytes.bytesFor`. -/
theorem toList_toBytes_toConcrete (v : FastBF128Ghash) :
    (ByteCodec.toBytes (toConcrete v)).toList = (ByteCodec.toBytes v).toList := by
  have h : CanonicalNat.toNat (toConcrete v) = CanonicalNat.toNat v := by
    rw [canonicalNat_toNat, ConcreteBF128Ghash.canonicalNat_toNat, toNat_toConcrete]
  change (Bytes.toVecLE (ByteCodec.width ConcreteBF128Ghash)
      (CanonicalNat.toNat (toConcrete v))).toList
    = (Bytes.toVecLE (ByteCodec.width FastBF128Ghash) (CanonicalNat.toNat v)).toList
  rw [Bytes.toList_toVecLE, Bytes.toList_toVecLE, ConcreteBF128Ghash.byteCodec_width,
    byteCodec_width, h]

/-- The same agreement as a `ByteArray` equality, the form a transcript sees. -/
theorem toByteArray_toConcrete (v : FastBF128Ghash) :
    ByteCodec.toByteArray (toConcrete v) = ByteCodec.toByteArray v := by
  have h := toList_toBytes_toConcrete v
  simp only [Vector.toList] at h
  unfold ByteCodec.toByteArray
  rw [Array.toList_inj.mp h]

end BF128Ghash.Fast.FastBF128Ghash
