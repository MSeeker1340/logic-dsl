import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.D1.AbstractSyntax
import LogicDsl.Logics.Relational.D1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Elaboration looks up relation signatures and checks the scope of the
variables. The checked body becomes a list of premises in source order.
A head variable needs a positive premise to give it a value.
-/

namespace LogicDsl.D1

open Lean
open LogicDsl.Utilities (identifierName distinctNames)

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

private def elabBody (context : Q1.FormulaContext) (source : TSyntax `d1Body) :
    CoreM (List Q1.Atom) := do
  match source with
  | `(d1Body| $atom:q1Atom) => return [← Q1.elabAtom context atom]
  | `(d1Body| $atom:q1Atom ∧ $rest:d1Body) =>
    let premise ← Q1.elabAtom context atom
    return premise :: (← elabBody context rest)
  | _ => throwErrorAt source "expected a nonempty sequence of atoms"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Elaborate a positive rule against the signatures visible at this item. -/
def elabRule (signatures : F0.Context) (source : TSyntax `d1Rule) : CoreM Rule := do
  let `(d1Rule| $[∀ $binders:ident*,]? $body:d1Body → $head:q1Atom) := source
    | throwErrorAt source "expected a positive rule"
  let binders := binders.getD #[]
  let scope ← elabBinders binders
  let context : Q1.FormulaContext := { signatures, scope }
  let premises ← elabBody context body
  let head ← Q1.elabAtom context head
  checkSafety binders premises [head]
  return ⟨premises, head⟩

end LogicDsl.D1
