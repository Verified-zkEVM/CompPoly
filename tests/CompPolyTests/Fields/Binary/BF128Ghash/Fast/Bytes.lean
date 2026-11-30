/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Fields.Binary.BF128Ghash.Fast.Bytes
public import CompPoly.Fields.Binary.BF128Ghash.Fast.Bytes

/-!
# Fast GHASH carrier: byte encoding

The byte encoding of `FastBF128Ghash` is checked on known bytes, against the encoding of
`ConcreteBF128Ghash`, through a round trip, and on inputs of the wrong length.
-/

public meta section

namespace CompPolyTests.GhashFastBytes

open BF128Ghash BF128Ghash.Fast FastBF128Ghash CompPoly

private def a : FastBF128Ghash := ⟨0xDEADBEEFCAFEBABE, 0x0123456789ABCDEF⟩
private def top : FastBF128Ghash := ⟨0, 0x8000000000000000⟩

#guard toString (repr (FastBF128Ghash.mk 1 2)) = "{ lo := 1, hi := 2 }"

-- Encoding: sixteen little-endian bytes, `lo` first, as for the specification
#guard ByteCodec.width FastBF128Ghash = 16
#guard (ByteCodec.toBytes (FastBF128Ghash.mk 0x0201 0x0403)).toList
  = [1, 2, 0, 0, 0, 0, 0, 0, 3, 4, 0, 0, 0, 0, 0, 0]
#guard (ByteCodec.toBytes top).toList
  = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80]
#guard (ByteCodec.toBytes (toConcrete a)).toList = (ByteCodec.toBytes a).toList
#guard (DeserializeOption.deserialize (serialize a : ByteArray) : Option FastBF128Ghash) = some a
example (v : FastBF128Ghash) :
    (ByteCodec.toBytes (toConcrete v)).toList = (ByteCodec.toBytes v).toList :=
  toList_toBytes_toConcrete v
example (v : FastBF128Ghash) : (serialize (toConcrete v) : ByteArray) = serialize v :=
  toByteArray_toConcrete v


-- Inputs of the wrong length are rejected
#guard (DeserializeOption.deserialize (ByteArray.mk (Array.replicate 15 0)) :
  Option FastBF128Ghash) = none
#guard (DeserializeOption.deserialize (ByteArray.mk (Array.replicate 17 0)) :
  Option FastBF128Ghash) = none

end CompPolyTests.GhashFastBytes
