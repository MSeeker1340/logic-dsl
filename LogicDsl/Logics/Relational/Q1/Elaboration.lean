import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A formula can describe a condition on a free variable. In the staffing
definition, the header supplies `person` as a parameter, and the
existential binds `org` within its body. When we use a formula in
`#check`, there is no header supplying parameters, so every variable
occurrence needs a binder in the formula. These two uses give the
elaborator different sets of names in scope at the root.

Each atom also needs a declared relation with the right number of
arguments, as in Chapter 1. This is a separate lookup. The label
`person` on the first position of `Works` describes the relation's
signature. The staffing definition's header is what binds the free
variable `person` in its formula.

A term elaborator therefore needs the names currently in scope.
It can turn a string literal into a constant directly. An identifier
becomes a variable if its name is in scope. Otherwise, the identifier
itself gives us the location for the diagnostic.

The shared utility `identifierName` gives us the written name for a
variable or binder, just as it did for names in F0.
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
by following the formula tree from its root to each atom. At an atom,
`F0.lookupRelation` finds the declared signature and
`F0.checkArity` reports a mismatch in the argument count. We can read
this case using those two contracts from F0.

Both sides of a conjunction inherit the same scope. An existential
extends that scope for its body. The recursive call for the body gets
the added names, while the other branches keep the scope they inherited.
Writing `∃ org country, ...` abbreviates nested binders, with `org`
on the outside. A right fold wraps the last name around the body
first. Parentheses determine the parsed tree and can then be discarded.
The quantifier rule uses `ident+` for one or more names. In a quotation
pattern, `$binders:ident*` captures that sequence.

Lean sees each quotation capture as a typed syntax wrapper and cannot
infer from these patterns that the recursive calls descend into smaller
trees. We mark this syntax-tree walk `partial`. Each recursive call
uses a child from the parsed node. The resulting formula has an
ordinary inductive type, which will let Lean check termination of its
evaluator by following its constructors.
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
If the header supplies only `person`, both occurrences of `org`
need a quantifier. The first tree puts both atoms under that
quantifier. In the second, the parentheses end its scope at the
employment atom, leaving the `org` in the location atom unbound.
A third tree leaves out the workplace argument altogether. Its
error follows from the arity of `Works`.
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
