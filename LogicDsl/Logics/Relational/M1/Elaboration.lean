import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.R1.Elaboration
import LogicDsl.Logics.Relational.M1.AbstractSyntax
import LogicDsl.Logics.Relational.M1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A well-formed membership test brings two independent checks together.
The expression on its right determines the number of terms we need. The
binders surrounding the test determine which variables those terms can
use. These checks need only signatures and scope, so we can reject a
malformed constraint before enumerating any models.

For instance, `p ∈ Employed` works inside the employment sentence
because its relation has one position and the quantifier binds p.
Changing just the relation to Works would leave a two-position relation
facing a single term. Moving the original test outside its quantifier
would keep the arity right but lose the value of p. Treating either
mistake as a false sentence would misleadingly send the model finder
looking for different employment tuples.

The membership helper delegates the right operand to R1. Its ordered
output labels already determine the required arity, including after
projection or composition. On the left, Q1 checks each term in the
current variable scope. The result contains all the information the
evaluator will need to interpret this test.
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

/-!
The two ways of writing membership can now share a meaning. A named atom
passes through the Q1 atom checker, which resolves its signature and its
arguments. We wrap the relation name in an R1 expression. For explicit
membership we use the helper above, passing a singleton list for unary
membership. Both routes produce the same formula constructor.

The recursive cases for connectives keep the same context for both
children. A quantifier changes the context for its body alone. In a
prefix binding several names, all are in scope when the body is checked.
Folding the names from the right wraps that body in one binder per name,
with the first written binder outermost.
-/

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

/-!
At the document boundary the initial variable scope is empty. Every
accepted occurrence is therefore either a literal or reachable from its
binder. This establishes that the evaluator will have a value for each
variable when it reaches the corresponding test. Whether the test
succeeds depends on a different input, the candidate interpretation.
-/

end LogicDsl.M1
