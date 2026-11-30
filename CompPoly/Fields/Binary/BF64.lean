/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicolas Schleicher
-/
module

public import CompPoly.Fields.Binary.BF64.Basic
public import CompPoly.Fields.Binary.BF64.Reduce
public import CompPoly.Fields.Binary.BF64.Impl
public import CompPoly.Fields.Binary.BF64.Ext2
public import CompPoly.Fields.Binary.BF64.Ext3

/-!
# `GF(2^64)` in a polynomial basis, and its quadratic and cubic extensions

Facade module. It re-exports the specification-side quotient model from
`CompPoly.Fields.Binary.BF64.Basic`, the reduction from `...Reduce`, the computable
nominal word carrier from `...Impl`, the degree-two extension from `...Ext2`, and the
degree-three extension from `...Ext3`. The carrier's compiled arithmetic runs on the word kernel
of `...Fast.Defs`.
-/

@[expose] public section
