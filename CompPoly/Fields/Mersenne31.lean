/-
Copyright (c) 2024 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Varun Thakore
-/

module

public import CompPoly.Fields.Mersenne31.Basic
public import CompPoly.Fields.Mersenne31.Fast
public import CompPoly.Fields.Mersenne31.LineFold

/-!
  # Mersenne31 prime field `2^{31} - 1`

  This facade exports the canonical `ZMod` model from `CompPoly.Fields.Mersenne31.Basic` and
  the native-word field implementation from `CompPoly.Fields.Mersenne31.Fast`. It also exports
  the circle group and canonical domains from `CompPoly.Fields.Mersenne31.Circle`, and the
  circle-to-line and canonical line folds from `CompPoly.Fields.Mersenne31.LineFold`.
-/

@[expose] public section
