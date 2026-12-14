/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public meta import CompPoly.Multilinear.Restriction
public import CompPoly.Multilinear.Restriction

/-!
# Multilinear table restriction tests

The table stores the squares of the indices. Distinct challenges outside the Boolean cube
test both interpolation and the order of the coordinates.
-/

open CompPoly CompPoly.CMlPolynomialEval

namespace CompPolyTests.Multilinear.Restriction

private meta def squares : CMlPolynomialEval ℤ 3 := #v[0, 1, 4, 9, 16, 25, 36, 49]

#guard bindTop squares 2 == #v[32, 49, 68, 89]
#guard bindBot squares 2 == #v[2, 14, 34, 62]
#guard bindBot (bindTop squares 2) 3 == bindTop (bindBot squares 3) 2

example (t : CMlPolynomialEval ℤ 3) :
    bindBot (bindTop t 2) 3 = bindTop (bindBot t 3) 2 :=
  bindBot_bindTop t 2 3

#guard restrictTop 0 squares #v[] == squares
#guard restrictBot 0 squares #v[] == squares
#guard restrictTop 2 squares #v[2, 3] == #v[140, 169]
#guard restrictBot 2 squares #v[2, 3] == #v[38, 118]

#guard evalMle (bindTop squares 2) #v[4, 3] == evalMle squares #v[4, 3, 2]
#guard evalMle (bindBot squares 2) #v[3, 4] == evalMle squares #v[2, 3, 4]
#guard evalMle (restrictTop 2 squares #v[2, 3]) #v[4] == evalMle squares #v[4, 3, 2]
#guard evalMle (restrictBot 2 squares #v[2, 3]) #v[4] == evalMle squares #v[2, 3, 4]
#guard restrictTop 3 squares #v[2, 3, 4] == #v[256]
#guard restrictBot 3 squares #v[2, 3, 4] == #v[358]

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_restrictTop' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evalMle_restrictTop

/--
info: 'CompPoly.CMlPolynomialEval.evalMle_restrictBot' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms evalMle_restrictBot

end CompPolyTests.Multilinear.Restriction
