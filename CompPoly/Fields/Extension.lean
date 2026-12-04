/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Derek Sorensen
-/
module

public import CompPoly.Fields.Extension.Arithmetic
public import CompPoly.Fields.Extension.Binomial
public import CompPoly.Fields.Extension.Bridge
public import CompPoly.Fields.Extension.Cardinality
public import CompPoly.Fields.Extension.Defs
public import CompPoly.Fields.Extension.Field
public import CompPoly.Fields.Extension.Map
public import CompPoly.Fields.Extension.Quadratic

/-!
# Computable field extensions

Facade for the field-extension stack. Extensions are `F[X] / f` for an arbitrary monic modulus
`f`; the binomial case `f = X^d - W` is the special case `BinomialParams.toExtensionParams`. See the
individual modules for details:

* `CompPoly/Fields/Extension/Binomial.lean` — irreducibility of `X^d - W` over a finite field,
  via Rabin's test collapsed to two base-field exponentiations.
* `CompPoly/Fields/Extension/Arithmetic.lean` — `ExtensionParams` (an arbitrary monic modulus), the
  binomial front-end `BinomialParams`, plus the coefficient-vector carrier `Ext P` with its ring
  operations (`shiftReduce`, `monomialMod`, `mul`) and the inverse candidate. Compiled code
  multiplies by Karatsuba at degree two and by a reduction table above that.
* `CompPoly/Fields/Extension/Defs.lean` — polynomial specifications and binomial correspondence.
* `CompPoly/Fields/Extension/Bridge.lean` — `toQuot : Ext P → AdjoinRoot P.poly`, the
  multiply-by-`X` law `toQuot_shiftReduce`, and the `CommRing` structure.
* `CompPoly/Fields/Extension/Cardinality.lean` — optional finiteness and cardinality certificates.
* `CompPoly/Fields/Extension/Quadratic.lean` — the conjugate, norm and norm inverse at degree
  two.
* `CompPoly/Fields/Extension/Field.lean` — bijectivity and the certified `Field` structure, whose
  compiled inverse is the norm inverse at degree two.
* `CompPoly/Fields/Extension/Map.lean` — base change of the parameters along a ring homomorphism,
  and transfer of irreducibility along a ring isomorphism.
-/

@[expose] public section
