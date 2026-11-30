/-
Copyright (c) 2024 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Varun Thakore
-/

module

public import CompPoly.Fields.Mersenne31.Basic
public import CompPoly.Fields.Mersenne31.CircleFold
public import CompPoly.Fields.Mersenne31.Fast

/-!
  # Mersenne31 prime field `2^{31} - 1`

  This facade exports the canonical `ZMod` model and the native-word field implementation.
  It also exports the circle group, canonical domains, and the circle-to-line fold.
-/

@[expose] public section
