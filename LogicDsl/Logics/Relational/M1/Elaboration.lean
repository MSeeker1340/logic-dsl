import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.R1.Elaboration
import LogicDsl.Logics.Relational.M1.AbstractSyntax
import LogicDsl.Logics.Relational.M1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A constraint can test a candidate model only after we know what each
variable refers to and how many values each membership test needs. For
`("start", "end") ∈ Edge⁺`, R1 checks that the closure has two
positions. Comparing that arity with the two terms checks the shape of
the test before we have chosen any edges.

In `∀ p, Person(p) → p ∈ Employed`, checking the binder extends the
scope used for both sides of the implication. Q1 resolves the variable
in that scope. The named atom and the explicit membership test both
produce a membership node, so the evaluator can handle them alike. A
document starts with an empty variable scope, which makes each accepted
constraint a sentence.
-/

namespace LogicDsl.M1

open Lean

private def elabMembership (context : Q1.FormulaContext) (source :
    Syntax)
    (terms : List (TSyntax `q1Term)) (relation : TSyntax `r1Expr) :
      CoreM Formula := do
  let (body, labels) ← R1.elabExpr context.signatures relation
  unless terms.length == labels.length do
    throwErrorAt source
      "membership expects {labels.length} arguments, got {terms.length}"
  let arguments ← terms.mapM (Q1.elabTerm context.scope)
  return .member arguments body

/--
Check relation arities and resolve each variable in its lexical scope.
-/
def elabFormula (context : Q1.FormulaContext) (source : TSyntax
    `m1Formula) :
    CoreM Formula := do
  match source with
  | `(m1Formula| $atom:q1Atom) =>
    let checked ← Q1.elabAtom context atom
    return .member checked.arguments (.relation checked.relation)
  | `(m1Formula| ($body:m1Formula)) =>
    elabFormula context body
  | `(m1Formula| $term:q1Term ∈ $relation:r1Expr) =>
    elabMembership context source [term] relation
  | `(m1Formula| ($terms:q1Term,*) ∈ $relation:r1Expr) =>
    elabMembership context source terms.getElems.toList relation
  | `(m1Formula| $left:q1Term = $right:q1Term) =>
    return .equal (← Q1.elabTerm context.scope left) (← Q1.elabTerm
      context.scope right)
  | `(m1Formula| ¬ $body:m1Formula) =>
    return .neg (← elabFormula context body)
  | `(m1Formula| $left:m1Formula ∧ $right:m1Formula) =>
    return .conj (← elabFormula context left) (← elabFormula context
      right)
  | `(m1Formula| $left:m1Formula ∨ $right:m1Formula) =>
    return .disj (← elabFormula context left) (← elabFormula context
      right)
  | `(m1Formula| $left:m1Formula → $right:m1Formula) =>
    return .implies (← elabFormula context left) (← elabFormula context
      right)
  | `(m1Formula| ∃ $binders:ident*, $body:m1Formula) =>
    let names := binders.toList.map Utilities.identifierName
    let bodyContext := { context with scope := names ++ context.scope }
    return names.foldr Formula.exists (← elabFormula bodyContext body)
  | `(m1Formula| ∀ $binders:ident*, $body:m1Formula) =>
    let names := binders.toList.map Utilities.identifierName
    let bodyContext := { context with scope := names ++ context.scope }
    return names.foldr Formula.forall (← elabFormula bodyContext body)
  | _ => throwErrorAt source "expected an M1 formula"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

end LogicDsl.M1
