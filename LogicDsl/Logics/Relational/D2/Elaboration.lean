import LogicDsl.Logics.Relational.D1.Elaboration
import LogicDsl.Logics.Relational.D2.AbstractSyntax
import LogicDsl.Logics.Relational.D2.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Consider writing ¬Blocked(z) first. The prefix already puts z in
scope, and changing the order leaves the conjunction's meaning intact.
We can elaborate each atom with the same signatures and binders, then
use its sign to choose a premise list. At evaluation time the positive
matches supply values before we test the negative list.

Checking an individual atom settles its name, arity, and scope.
Whether its relation will be complete in time depends on the other
rules in the program.
-/

namespace LogicDsl.D2

open Lean

private def elabLiteral (context : Q1.FormulaContext) (source : TSyntax
    `d2Literal) :
    CoreM (List Q1.Atom × List Q1.Atom) := do
  match source with
  | `(d2Literal| $atom:q1Atom) =>
    return ([← Q1.elabAtom context atom], [])
  | `(d2Literal| ¬$atom:q1Atom) =>
    return ([], [← Q1.elabAtom context atom])
  | _ => throwErrorAt source "expected an atom or a negated atom"

private def elabBody (context : Q1.FormulaContext) (source : TSyntax
    `d2Body) :
    CoreM (List Q1.Atom × List Q1.Atom) := do
  match source with
  | `(d2Body| $literal:d2Literal) =>
    elabLiteral context literal
  | `(d2Body| $literal:d2Literal ∧ $rest:d2Body) =>
    let (positive, negative) ← elabLiteral context literal
    let (remainingPositive, remainingNegative) ← elabBody context rest
    return (positive ++ remainingPositive, negative ++
      remainingNegative)
  | _ => throwErrorAt source "expected a nonempty sequence of literals"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Elaborate a rule with positive and negated premises. -/
def elabRule (signatures : F0.Context) (source : TSyntax `d2Rule) :
    CoreM Rule := do
  let `(d2Rule| $[∀ $binders:ident*,]? $body:d2Body → $head:q1Atom) :=
    source
    | throwErrorAt source "expected a stratified Datalog rule"
  let binders := binders.getD #[]
  let scope ← D1.elabBinders binders
  let context : Q1.FormulaContext := { signatures, scope }
  let (positive, negative) ← elabBody context body
  let head ← Q1.elabAtom context head
  return { binders := scope, premises := positive, head, negative }

end LogicDsl.D2
