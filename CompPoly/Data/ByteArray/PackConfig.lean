/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CompPoly Contributors
-/
module

public meta import Lean.Elab.Command

/-! # Opt-in C implementations for the byte-array word accessors -/

public meta section

open Lean Elab Command

register_option CompPoly.packedWordExterns : Bool := {
  defValue := false
  descr := "compile the packed word accessors with the optional inline C implementations"
}

/-- Elaborate a word accessor with inline C when the native build option is enabled. -/
elab "packed_word_accessor " code:str definition:command : command => do
  if CompPoly.packedWordExterns.get (← getOptions) then
    match definition with
    | `(command| $[$doc:docComment]? def $id:declId $sig:optDeclSig := $body:term) =>
      let backend := mkIdent `c
      elabCommand (←
        `(command| $[$doc:docComment]? @[extern $backend inline $code] def $id $sig := $body))
    | _ => throwError "expected a word accessor definition"
  else
    elabCommand definition
