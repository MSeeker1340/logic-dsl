import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
The grammar accepts both groupings of the staffing formula. We want
to test a person, so `person` is the one name we supply when elaboration
begins. Its value will come later, when we test the formula. The
existential makes `org` available within its body. In the shorter
grouping, that body ends at `Works`, leaving the `org` in `Located`
without a binding.

The set of names available at an occurrence is its *scope*. The
term elaborator can use that scope to detect an unbound identifier.
A string literal already names its object.

The `q1Term` tag on `TSyntax` identifies the input category. Each
quotation pattern still checks the shape of the node it receives.
The fallback reports an error when neither term pattern matches.
-/

namespace LogicDsl.Q1

open Lean
open LogicDsl.Utilities (identifierName)

/-- The term denoted by a literal or by a variable in scope. -/
private def elabTerm (scope : List String) (source : TSyntax `q1Term) : CoreM Term := do
  match source with
  | `(q1Term| $literal:str) => return .constant literal.getString
  | `(q1Term| $identifier:ident) =>
    let name := identifierName identifier
    unless scope.contains name do
      throwErrorAt identifier "unbound variable '{name}'"
    return .variable name
  | _ => throwErrorAt source "expected a constant or variable"

/-!
Checking a term assumes we know the names in scope. We can supply them
by following the formula tree from its root to each atom. The atom's
quotation pattern captures its comma-separated arguments. `getElems`
gives us their syntax nodes in order, with the commas left out. That
gives `F0.checkArity` a count to compare with the signature from
`F0.lookupRelation`. With the arity checked, `mapM` runs `elabTerm`
on each argument in order. It collects the terms in `CoreM` or
propagates the first elaboration error.

Both sides of a conjunction inherit the same scope. An existential
extends that scope for its body. The recursive call for the body gets
the added names, while the other branches keep the scope they inherited.
For a sequence of binder names, the first written name becomes the
outermost quantifier. A right fold wraps the last name around the body
first. Parentheses determine the parsed tree and can then be discarded.
The `+` in the quantifier grammar requires at least one name. The
`*` in the quotation splice `$binders:ident*` captures the sequence
of names that the parser already found.

Lean sees each quotation capture as a typed syntax wrapper and cannot
infer from these patterns that each recursive call follows a child of
the parsed node. `partial` lets the elaborator run without a termination
proof. The evaluator will recurse over `Formula`, whose constructors
expose the smaller subformulas to Lean's termination checker.
-/

/-- The formula denoted by the input in the given relation and variable contexts. -/
partial def elabFormula (relations : F0.Context) (scope : List String)
    (source : TSyntax `q1Formula) : CoreM Formula := do
  match source with
  | `(q1Formula| $relation:ident ($arguments:q1Term,*)) =>
    let signature ← F0.lookupRelation relations relation
    F0.checkArity signature source arguments.getElems.size
    let terms ← arguments.getElems.toList.mapM (elabTerm scope)
    return .atom ⟨signature.name, terms⟩
  | `(q1Formula| ($body:q1Formula)) =>
    elabFormula relations scope body
  | `(q1Formula| $left:q1Formula ∧ $right:q1Formula) =>
    return .conj (← elabFormula relations scope left) (← elabFormula relations scope right)
  | `(q1Formula| ∃ $binders:ident*, $body:q1Formula) =>
    let names := binders.toList.map identifierName
    let formula ← elabFormula relations (names ++ scope) body
    return names.foldr Formula.exists formula
  | _ => throwErrorAt source "expected a conjunctive formula"

/-!
The two trees from the grammar let us isolate the scope check.
If the initial scope contains only `person`, both occurrences of `org`
need a quantifier. The first tree puts both atoms under that
quantifier. In the second, the parentheses end its scope at the
employment atom, leaving the `org` in the location atom unbound.
A third tree leaves out the workplace argument altogether. Its
error follows from the arity of `Works`.

For these examples, we want `#eval` to show the constructed formula
on success and the diagnostic text on rejection. `CoreM` runs the
elaborator, and `Except String Formula` carries either result.
-/

namespace Examples

private def readStaffFormula (source : TSyntax `q1Formula) : CoreM (Except String Formula) := do
  let relations ← F0.elabDeclaration {} (← `(f0Decl| def Works(person, org)))
  let relations ← F0.elabDeclaration relations (← `(f0Decl| def Located(org, country)))
  try
    return .ok (← elabFormula relations ["person"] source)
  catch error =>
    return .error (← error.toMessageData.toString)

#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| ∃ org, Works(person, org) ∧ Located(org, "nz")))
-- Except.ok (LogicDsl.Q1.Formula.exists
--   "org"
--   (LogicDsl.Q1.Formula.conj
--     (LogicDsl.Q1.Formula.atom
--       { relation := "Works", arguments := [LogicDsl.Q1.Term.variable "person", LogicDsl.Q1.Term.variable "org"] })
--     (LogicDsl.Q1.Formula.atom
--       { relation := "Located", arguments := [LogicDsl.Q1.Term.variable "org", LogicDsl.Q1.Term.constant "nz"] })))

#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| (∃ org, Works(person, org)) ∧ Located(org, "nz")))
-- Except.error "unbound variable 'org'"

#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| Works(person)))
-- Except.error "relation 'Works' expects 2 arguments, got 1"

end Examples

/-!
The accepted formula tells us which values must agree. It says nothing
yet about whether Alice or Ben has a matching workplace. To answer
that, we need to try values and check the resulting atoms against the
recorded facts.
-/

end LogicDsl.Q1
