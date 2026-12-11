import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.R1.AbstractSyntax
import LogicDsl.Logics.Relational.R1.Grammar
import LogicDsl.Utilities.Syntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Checking an algebra expression means determining the shape of its result
before we know a single tuple. Knowing just the arity would let us
reject a three-position header for a two-position result. It would leave
us unable to tell which position a subsequent projection calls
`country`. We therefore calculate an ordered list of output labels
alongside the checked expression.

Consider the product of `Works(person, org)` with
`Located(org, country)`. The labels in order are person, org, org,
country. The product is meaningful even with the two occurrences of org.
The difficulty arises when a test asks to read org. If we quietly chose
its first occurrence on both sides of an intended workplace comparison,
the test would always pass. Instead we accept a label reference only
when it identifies exactly one position.
-/

namespace LogicDsl.R1

open Lean
open Utilities (identifierName distinctNames)

/-- The signatures for lookup and the declarations in source order. -/
structure Context where
  signatures : F0.Context := {}
  declarations : Array Declaration := #[]

/-!
The context keeps signatures for looking up names and a separate
sequence of declarations for evaluating their bodies in order. At a
label reference, `zipIdx` attaches indices starting at zero. The empty,
singleton, and longer lists of matches correspond to three things we can
tell the author. The label is missing, its position is known, or several
positions answer to it.
-/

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
Now apply the renaming definition from the grammar. The product with
`Location` has labels person, org, site, country. Elaborating
`σ(org = site)` over it produces a comparison of positions 1 and 2. The
selection returns the same four labels. A projection asking for person
and country produces indices 0 and 3 and returns just those two labels.
This calculation starts inside, with the operand. Only its result tells
us how to resolve the outer operation.

Read the branches of the elaborator as rules for passing labels up the
tree. Product concatenates its lists. Composition discards the final
left label and the initial right label, so neither list may be empty.
Closure connects pairs and preserves their two labels. Union and
difference compare by position and require equal arities. If the
operands use different labels, the left list supplies the names of the
result. Projection checks both that every requested label resolves and
that the request itself contains no repetitions.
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
In each recursive branch the quoted syntax pattern exposes a child of
the expression being checked. Lean needs that child to be smaller, even
when a recursive call happens inside a monadic computation. The
syntax-size lemma in the Utilities appendix establishes the decrease
from the parsed node and the selected child.

At a definition there are two contexts worth distinguishing. We check
the new header and can already look up its result labels. We check the
body against the signatures from *before* adding the header. A body may
use an earlier definition but cannot accidentally define its own meaning
in terms of itself. At the boundary we compare the body arity with the
header arity. The header can now rename every position without changing
the computed tuples.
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
