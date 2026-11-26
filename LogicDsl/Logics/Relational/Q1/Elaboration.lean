import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A parsed formula records where each name occurs. To use it as a query,
we must establish what introduces each name. Chapter 1 checked that an
atom names a declared relation and has the right number of arguments.
A formula also has variables. For instance, in the staffing formula the
definition header introduces `person` and the existential introduces `org`.
Even though the signature of `Works` labels its first position `person`,
that label alone supplies no binding for a variable in a formula.

Pass the names currently in scope to the term elaborator. If an
identifier has no binding there, report the error at that identifier.
A string literal can become a constant immediately.

The shared utility `identifierName` gives us the written name for a
variable or binder, as it did for names in F0. You can skip its definition
and follow how the elaborator uses that name to check scope.
-/

namespace LogicDsl.Q1

open Lean
open LogicDsl.Utilities (identifierName)

/-- Read a term, checking a variable against the names currently in scope. -/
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
by following the formula tree from its root to each atom. At an atom,
`F0.lookupRelation` finds the declared signature and
`F0.checkArity` reports a mismatch in the argument count. We can read
this case using those two contracts from F0.

For a conjunction, both sides start with the same scope. For an
existential, pass the added names to the recursive call on the body.
The unchanged scope is still available to other branches of the tree.
Writing `∃ org country, ...` abbreviates nested binders, with `org`
on the outside. A right fold wraps the last name around the body
first. The two operator categories let the same patterns read both
spellings. Parentheses determine the parsed tree and can then be
discarded.

Lean sees each quotation capture as a typed syntax wrapper and cannot
infer from these patterns that the recursive calls descend into smaller
trees. We mark this syntax-tree walk `partial`. Each recursive call
uses a child from the parsed node. The resulting formula has an
ordinary inductive type, which will let Lean check termination of its
evaluator by following its constructors.
-/

/-- Translate a formula using the declared relations and the variables in scope. -/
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
  | `(q1Formula| $left:q1Formula $_:q1And $right:q1Formula) =>
    return .conj (← elabFormula relations scope left) (← elabFormula relations scope right)
  | `(q1Formula| $_:q1Exists $binders:ident*, $body:q1Formula) =>
    let names := binders.toList.map identifierName
    let formula ← elabFormula relations (names ++ scope) body
    return names.foldr Formula.exists formula
  | _ => throwErrorAt source "expected a conjunctive formula"

/-!
We can test the scope check with the two trees from the grammar.
Supply just `person` in the header. With both atoms inside the binder,
both occurrences of `org` are in scope. Now close the parentheses after
the employment atom. The parser still succeeds, but the
second occurrence of `org` now lacks a binding. Omitting the workplace
argument of `Works` gives a different error because its signature
requires two arguments.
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
