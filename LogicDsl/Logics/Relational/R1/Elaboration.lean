import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.R1.AbstractSyntax
import LogicDsl.Logics.Relational.R1.Grammar
import LogicDsl.Utilities.Syntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
An expression's columns follow its tuple positions. The declaration header
can give those columns new names for subsequent uses of the relation.
-/

namespace LogicDsl.R1

open Lean
open Utilities (identifierName distinctNames)

/-- The signatures for lookup and the declarations in source order. -/
structure Context where
  signatures : F0.Context := {}
  declarations : Array Declaration := #[]

/-- The checked expression together with its ordered column labels. -/
def elabExpr (signatures : F0.Context) (source : TSyntax `r1Expr) :
    CoreM (Expr × List String) := do
  match source with
  | `(r1Expr| $name:ident) =>
    let signature ← F0.lookupRelation signatures name
    return (.relation signature.name, signature.labels)
  | `(r1Expr| ($body:r1Expr)) =>
    elabExpr signatures body
  | `(r1Expr| π($labels:ident,*) $input:r1Expr) =>
    let (body, columns) ← elabExpr signatures input
    let projected ← distinctNames labels.getElems fun label =>
      m!"duplicate projection label '{label}'"
    let positions ← labels.getElems.toList.mapM fun label => do
      let name := identifierName label
      let locations := (columns.zipIdx).filter (fun (column, _) => column == name)
      match locations with
      | [(_, position)] => pure position
      | [] => throwErrorAt label "unknown projection label '{name}'"
      | _ => throwErrorAt label "ambiguous projection label '{name}'"
    return (.project positions body, projected)
  | `(r1Expr| ⁺ $input:r1Expr) =>
    let (body, columns) ← elabExpr signatures input
    unless columns.length == 2 do
      throwErrorAt input "transitive closure requires a binary relation"
    return (.closure body, columns)
  | `(r1Expr| $left:r1Expr · $right:r1Expr) =>
    let (lhs, leftColumns) ← elabExpr signatures left
    let (rhs, rightColumns) ← elabExpr signatures right
    let _ :: rightTail := rightColumns
      | throwErrorAt right "composition requires a column on the right"
    if leftColumns.isEmpty then
      throwErrorAt left "composition requires a column on the left"
    return (.join lhs rhs, leftColumns.dropLast ++ rightTail)
  | `(r1Expr| $left:r1Expr ∪ $right:r1Expr) =>
    let (lhs, leftColumns) ← elabExpr signatures left
    let (rhs, rightColumns) ← elabExpr signatures right
    unless leftColumns.length == rightColumns.length do
      throwErrorAt right "union requires operands of equal arity"
    return (.union lhs rhs, leftColumns)
  | `(r1Expr| $left:r1Expr ∖ $right:r1Expr) =>
    let (lhs, leftColumns) ← elabExpr signatures left
    let (rhs, rightColumns) ← elabExpr signatures right
    unless leftColumns.length == rightColumns.length do
      throwErrorAt right "difference requires operands of equal arity"
    return (.difference lhs rhs, leftColumns)
  | _ => throwErrorAt source "expected a relational expression"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Check a header and its optional body, with only earlier names in scope in the body. -/
def elabDeclaration (context : Context) (source : TSyntax `r1Decl) : CoreM Context := do
  let `(r1Decl| $header:f0Decl $[:= $body:r1Expr]?) := source
    | throwErrorAt source "expected a relation declaration"
  let `(f0Decl| def $name:ident ($_:ident,*)) := header
    | throwErrorAt header "expected a declaration header"
  let signatures ← F0.elabDeclaration context.signatures header
  let signature ← F0.lookupRelation signatures name
  let checkedBody ← body.mapM fun expression => do
    let (checked, columns) ← elabExpr context.signatures expression
    F0.checkArity signature expression columns.length
    pure checked
  return { signatures, declarations := context.declarations.push ⟨signature, checkedBody⟩ }

end LogicDsl.R1
