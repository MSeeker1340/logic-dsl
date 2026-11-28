import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.D1.AbstractSyntax
import LogicDsl.Logics.Relational.D1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Elaboration looks up relation signatures and checks the scope of the
variables. A head variable needs a positive premise to give it a value.
-/

namespace LogicDsl.D1

open Lean
open LogicDsl.Utilities (identifierName distinctNames)

/-- Check a rule atom against the declared relations and the rule's binder scope. -/
def elabAtom (context : F0.Context) (scope : List String) (source : TSyntax `d1Atom) :
    CoreM Q1.Atom := do
  let `(d1Atom| $relation:ident ($arguments:q1Term,*)) := source
    | throwErrorAt source "expected a rule atom"
  let signature ← F0.lookupRelation context relation
  F0.checkArity signature source arguments.getElems.size
  let terms ← arguments.getElems.toList.mapM (Q1.elabTerm scope)
  return ⟨signature.name, terms⟩

def elabBinders (binders : Array Ident) : CoreM (List String) :=
  distinctNames binders fun name => m!"duplicate rule binder '{name}'"

private def variables (atom : Q1.Atom) : List String :=
  atom.arguments.filterMap fun
    | .variable name => some name
    | .constant _ => none

/-- Require each head or negative variable to occur in a positive premise. -/
def checkSafety (binders : Array Ident) (positive restricted : List Q1.Atom) : CoreM Unit := do
  let positiveVariables := positive.flatMap variables
  let restrictedVariables := restricted.flatMap variables
  for binder in binders do
    let name := identifierName binder
    if restrictedVariables.contains name && !positiveVariables.contains name then
      throwErrorAt binder "unsafe variable '{name}': must occur in a positive premise"

private def elabBody (context : F0.Context) (scope : List String)
    (source : TSyntax `d1Body) : CoreM (List Q1.Atom) := do
  match source with
  | `(d1Body| $atom:d1Atom) => return [← elabAtom context scope atom]
  | `(d1Body| ($body:d1Body)) => elabBody context scope body
  | `(d1Body| $left:d1Body ∧ $right:d1Body) =>
    return (← elabBody context scope left) ++ (← elabBody context scope right)
  | _ => throwErrorAt source "expected a conjunction of positive atoms"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Elaborate a positive rule against the signatures visible at this item. -/
def elabRule (context : F0.Context) (source : TSyntax `d1Rule) : CoreM Rule := do
  let `(d1Rule| $[∀ $binders:ident*,]? $body:d1Body → $head:d1Atom) := source
    | throwErrorAt source "expected a positive rule"
  let binders := binders.getD #[]
  let scope ← elabBinders binders
  let premises ← elabBody context scope body
  let head ← elabAtom context scope head
  checkSafety binders premises [head]
  return ⟨premises, head⟩

end LogicDsl.D1
