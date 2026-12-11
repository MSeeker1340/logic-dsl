import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.R1.AbstractSyntax
import LogicDsl.Logics.Relational.R1.Grammar
import LogicDsl.Utilities.Syntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A position label lets us specify which component to inspect without
counting from the start of a tuple. To turn that label into an index,
we must know the ordered labels produced by the operand. A product of
`Works(person, org)` and `Located(org, country)` has two positions
called `org`. The product itself is well defined. A selection asking
for `org` on that product would leave us to guess which position to
read.

We can give the location relation new labels with the definition
`def Location(site, country) := Located`.
In the product with `Location`, the test
`org = site` compares indices 1 and 2, counting from zero. The lookup
below accepts precisely one occurrence of a label.
-/

namespace LogicDsl.R1

open Lean
open Utilities (identifierName distinctNames)

/-- The signatures for lookup and the declarations in source order. -/
structure Context where
  signatures : F0.Context := {}
  declarations : Array Declaration := #[]

private def elabPosition (labels : List String) (operation : String)
    (label : Ident) :
    CoreM Nat := do
  let name := identifierName label
  let locations := labels.zipIdx.filter (fun (candidate, _) =>
    candidate == name)
  match locations with
  | [(_, position)] => return position
  | [] => throwErrorAt label "unknown {operation} label '{name}'"
  | _ => throwErrorAt label "ambiguous {operation} label '{name}'"

private def elabSelectionOperand (labels : List String) (source :
    TSyntax `r1SelectionOperand) :
    CoreM SelectionOperand := do
  match source with
  | `(r1SelectionOperand| $label:ident) =>
    return .position (← elabPosition labels "selection" label)
  | `(r1SelectionOperand| $value:str) => return .literal value.getString
  | _ => throwErrorAt source "expected a position label or a literal"

/-!
Each recursive call returns an expression and its labels. Selection
passes the labels on. Projection returns the requested labels in the
requested order and rejects repeated labels. Closure needs two input
positions and keeps both labels.
Composition drops the last label on the left and the
first on the right, so each operand needs at least one position. Union
and difference compare whole tuples by position. Equal arities suffice,
and later operations see the left operand's labels.

A parsed operand is a child of the enclosing syntax. The size lemma
from the Utilities appendix lets Lean use that fact to check
termination of the recursive calls.
-/

/-- The checked expression together with its ordered position labels. -/
def elabExpr (signatures : F0.Context) (source : TSyntax `r1Expr) :
    CoreM (Expr × List String) := do
  match source with
  | `(r1Expr| $name:ident) =>
    let signature ← F0.lookupRelation signatures name
    return (.relation signature.name, signature.labels)
  | `(r1Expr| ($body:r1Expr)) =>
    elabExpr signatures body
  | `(r1Expr| σ($left:r1SelectionOperand = $right:r1SelectionOperand)
    $input:r1Expr) =>
    let (body, labels) ← elabExpr signatures input
    let lhs ← elabSelectionOperand labels left
    let rhs ← elabSelectionOperand labels right
    return (.select lhs rhs body, labels)
  | `(r1Expr| π($labels:ident,*) $input:r1Expr) =>
    let (body, inputLabels) ← elabExpr signatures input
    let projected ← distinctNames labels.getElems fun label =>
      m!"duplicate projection label '{label}'"
    let positions ← labels.getElems.toList.mapM (elabPosition
      inputLabels "projection")
    return (.project positions body, projected)
  | `(r1Expr| $input:r1Expr ⁺) =>
    let (body, inputLabels) ← elabExpr signatures input
    unless inputLabels.length == 2 do
      throwErrorAt input "transitive closure requires a binary relation"
    return (.closure body, inputLabels)
  | `(r1Expr| $left:r1Expr · $right:r1Expr) =>
    let (lhs, leftLabels) ← elabExpr signatures left
    let (rhs, rightLabels) ← elabExpr signatures right
    let _ :: rightTail := rightLabels
      | throwErrorAt right
        "composition requires the right operand to have positive arity"
    if leftLabels.isEmpty then
      throwErrorAt left
        "composition requires the left operand to have positive arity"
    return (.compose lhs rhs, leftLabels.dropLast ++ rightTail)
  | `(r1Expr| $left:r1Expr × $right:r1Expr) =>
    let (lhs, leftLabels) ← elabExpr signatures left
    let (rhs, rightLabels) ← elabExpr signatures right
    return (.product lhs rhs, leftLabels ++ rightLabels)
  | `(r1Expr| $left:r1Expr ∪ $right:r1Expr) =>
    let (lhs, leftLabels) ← elabExpr signatures left
    let (rhs, rightLabels) ← elabExpr signatures right
    unless leftLabels.length == rightLabels.length do
      throwErrorAt right "union requires operands of equal arity"
    return (.union lhs rhs, leftLabels)
  | `(r1Expr| $left:r1Expr ∖ $right:r1Expr) =>
    let (lhs, leftLabels) ← elabExpr signatures left
    let (rhs, rightLabels) ← elabExpr signatures right
    unless leftLabels.length == rightLabels.length do
      throwErrorAt right "difference requires operands of equal arity"
    return (.difference lhs rhs, leftLabels)
  | _ => throwErrorAt source "expected a relational expression"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-!
A definition can rename every position at once. We check the number of
labels in its header against the arity produced by its body. Checking
the body with the earlier signatures ensures that evaluation can
compute declarations in order.
-/

/--
Check a header and its optional body, with only earlier names in scope
in the body.
-/
def elabDeclaration (context : Context) (source : TSyntax `r1Decl) :
    CoreM Context := do
  let `(r1Decl| $header:f0Decl $[:= $body:r1Expr]?) := source
    | throwErrorAt source "expected a relation declaration"
  let `(f0Decl| def $name:ident ($_:ident,*)) := header
    | throwErrorAt header "expected a declaration header"
  let signatures ← F0.elabDeclaration context.signatures header
  let signature ← F0.lookupRelation signatures name
  let checkedBody ← body.mapM fun expression => do
    let (checked, labels) ← elabExpr context.signatures expression
    F0.checkArity signature expression labels.length
    pure checked
  return { signatures, declarations :=
    context.declarations.push ⟨signature, checkedBody⟩ }

end LogicDsl.R1
