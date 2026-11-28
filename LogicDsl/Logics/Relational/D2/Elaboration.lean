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

private def elabBody (context : F0.Context) (scope : List String)
    (source : TSyntax `d2Body) : CoreM (List Q1.Atom × List Q1.Atom) := do
  match source with
  | `(d2Body| $atom:d1Atom) => return ([← D1.elabAtom context scope atom], [])
  | `(d2Body| ¬$atom:d1Atom) => return ([], [← D1.elabAtom context scope atom])
  | `(d2Body| ($body:d2Body)) => elabBody context scope body
  | `(d2Body| $left:d2Body ∧ $right:d2Body) =>
    let (leftPositive, leftNegative) ← elabBody context scope left
    let (rightPositive, rightNegative) ← elabBody context scope right
    return (leftPositive ++ rightPositive, leftNegative ++ rightNegative)
  | _ => throwErrorAt source "expected a conjunction of premises"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Elaborate a rule and check that its positive premises bind the needed variables. -/
def elabRule (context : F0.Context) (source : TSyntax `d2Rule) : CoreM Rule := do
  let `(d2Rule| $[∀ $binders:ident*,]? $body:d2Body → $head:d1Atom) := source
    | throwErrorAt source "expected a stratified Datalog rule"
  let binders := binders.getD #[]
  let scope ← D1.elabBinders binders
  let (positive, negative) ← elabBody context scope body
  let head ← D1.elabAtom context scope head
  D1.checkSafety binders positive (head :: negative)
  return { premises := positive, head, negative }

end LogicDsl.D2
