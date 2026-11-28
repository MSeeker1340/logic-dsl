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

/-- Elaborate a positive rule against the signatures visible at this item. -/
def elabRule (signatures : F0.Context) (source : TSyntax `d1Rule) : CoreM Rule := do
  let `(d1Rule| $[∀ $binders:ident*,]? $body:q1Conjunction → $head:q1Atom) := source
    | throwErrorAt source "expected a positive rule"
  let binders := binders.getD #[]
  let scope ← elabBinders binders
  let context : Q1.FormulaContext := { signatures, scope }
  let formula ← Q1.elabConjunction context body
  let some premises := formula.toConjuncts?
    | throwErrorAt body "a positive rule body cannot contain existential quantifiers"
  let head ← Q1.elabAtom context head
  checkSafety binders premises [head]
  return ⟨premises, head⟩

end LogicDsl.D1
