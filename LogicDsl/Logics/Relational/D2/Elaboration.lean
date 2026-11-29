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
open LogicDsl.Utilities (identifierName)

/-- Require a bound variable used in a negated premise to occur in a positive premise. -/
private def checkNegativeSafety (binder : Ident) (positive negative : List Q1.Atom) : CoreM Unit :=
  let name := identifierName binder
  if negative.any (·.hasVariable name) && !(positive.any (·.hasVariable name)) then
    throwErrorAt binder "unsafe variable '{name}': must occur in a positive premise"
  else
    pure ()

private def elabLiteral (context : Q1.FormulaContext) (source : TSyntax `d2Literal) :
    CoreM (List Q1.Atom × List Q1.Atom) := do
  match source with
  | `(d2Literal| $atom:q1Atom) =>
    return ([← Q1.elabAtom context atom], [])
  | `(d2Literal| ¬$atom:q1Atom) =>
    return ([], [← Q1.elabAtom context atom])
  | _ => throwErrorAt source "expected an atom or a negated atom"

private def elabBody (context : Q1.FormulaContext) (source : TSyntax `d2Body) :
    CoreM (List Q1.Atom × List Q1.Atom) := do
  match source with
  | `(d2Body| $literal:d2Literal) =>
    elabLiteral context literal
  | `(d2Body| $literal:d2Literal ∧ $rest:d2Body) =>
    let (positive, negative) ← elabLiteral context literal
    let (remainingPositive, remainingNegative) ← elabBody context rest
    return (positive ++ remainingPositive, negative ++ remainingNegative)
  | _ => throwErrorAt source "expected a nonempty sequence of literals"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Elaborate a rule and check that its positive premises bind the needed variables. -/
def elabRule (signatures : F0.Context) (source : TSyntax `d2Rule) : CoreM Rule := do
  let `(d2Rule| $[∀ $binders:ident*,]? $body:d2Body → $head:q1Atom) := source
    | throwErrorAt source "expected a stratified Datalog rule"
  let binders := binders.getD #[]
  let scope ← D1.elabBinders binders
  let context : Q1.FormulaContext := { signatures, scope }
  let (positive, negative) ← elabBody context body
  let head ← Q1.elabAtom context head
  for binder in binders do
    D1.checkHeadSafety binder positive head
    checkNegativeSafety binder positive negative
  return { premises := positive, head, negative }

end LogicDsl.D2
