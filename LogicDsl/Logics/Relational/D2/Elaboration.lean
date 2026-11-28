import LogicDsl.Logics.Relational.D1.Elaboration
import LogicDsl.Logics.Relational.D2.AbstractSyntax
import LogicDsl.Logics.Relational.D2.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
The elaborator separates the positive and negative premises. It checks
that variables in a negative premise, like head variables, occur in a
positive premise. Their values are then available when we test absence.
-/

namespace LogicDsl.D2

open Lean

private def elabBody (context : Q1.FormulaContext)
    (source : TSyntax `d2Body) : CoreM (List Q1.Atom × List Q1.Atom) := do
  let `(d2Body| $literals:d2Literal∧*) := source
    | throwErrorAt source "expected a nonempty sequence of literals"
  let mut positive := #[]
  let mut negative := #[]
  for literal in literals.getElems do
    match literal with
    | `(d2Literal| $atom:q1Atom) =>
      positive := positive.push (← Q1.elabAtom context atom)
    | `(d2Literal| ¬$atom:q1Atom) =>
      negative := negative.push (← Q1.elabAtom context atom)
    | _ => throwErrorAt literal "expected an atom or a negated atom"
  return (positive.toList, negative.toList)

/-- Elaborate a rule and check that its positive premises bind the needed variables. -/
def elabRule (signatures : F0.Context) (source : TSyntax `d2Rule) : CoreM Rule := do
  let `(d2Rule| $[∀ $binders:ident*,]? $body:d2Body → $head:q1Atom) := source
    | throwErrorAt source "expected a stratified Datalog rule"
  let binders := binders.getD #[]
  let scope ← D1.elabBinders binders
  let context : Q1.FormulaContext := { signatures, scope }
  let (positive, negative) ← elabBody context body
  let head ← Q1.elabAtom context head
  D1.checkSafety binders positive (head :: negative)
  return { premises := positive, head, negative }

end LogicDsl.D2
