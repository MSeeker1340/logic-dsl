import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Both staffing formulas from the parser checks contain the same atom
`Located(org, "nz")`. In the first formula, `∃ org` covers that atom.
In the second it covers only `Works`. We supply `person` from outside
because the question is about a person. That leaves the `org` in the
second `Located` without a binding.

What would let us tell those two occurrences apart when we reach
them? At each occurrence we can carry a list of available names, its
*scope*. The first `Located` gets `["org", "person"]` and the second
gets `["person"]`. These lists give the names we can use. Their values
will come later, when we test the formula.
-/

namespace LogicDsl.Q1

open Lean
open LogicDsl.Utilities (identifierName)

/-!
`elabTerm` takes that list and the parsed term `source`. The
`$identifier:ident` pattern captures `org`, and `scope.contains name`
decides whether it becomes `Term.variable "org"` or an error.
The `$literal:str` pattern handles `"nz"` directly because it already
names an object. The final case reports an error if neither pattern
matches the node tagged `q1Term`.
-/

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
Where do the two scopes come from? In the first tree, elaboration
starts at `∃ org` with `["person"]`. The quantifier adds `org` before
the recursive call on its body, and the conjunction passes the resulting
list to both atoms. In the second tree the conjunction is outside the
quantifier. Its right-hand call on `Located` therefore gets the original
list. Once we reach an atom, Chapter 1's signature lookup and arity
check still apply. The scope we carried down supplies the additional
input that `elabTerm` needs for each argument.

`elabFormula` recurses on the children of the parsed node. For example,
the binder pattern captures `body` as another `TSyntax` value. The
capture gives us the body to elaborate, but Lean's termination checker
cannot infer from the quotation pattern that `body` is smaller than
`source`.

We use `partial` so Lean can compile this walk without a termination
proof. When Lean runs the `CoreM` action, it executes the recursive
body and returns a `Formula` on success. Lean's kernel treats
`elabFormula` as opaque, so a proof cannot unfold it to compute the
result. Running the action is enough for the examples below and for
the `dsl` command we will extend later in the chapter.
[Partial functions in the Lean reference](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/#partial-functions)
-/

/-- The formula denoted by the input in the given relation and variable contexts. -/
partial def elabFormula (relations : F0.Context) (scope : List String)
    (source : TSyntax `q1Formula) : CoreM Formula := do
  match source with
  | `(q1Formula| $relation:ident ($arguments:q1Term,*)) =>
    let signature ← F0.lookupRelation relations relation
    -- getElems gives us the argument nodes in order, without the commas.
    F0.checkArity signature source arguments.getElems.size
    -- Each term can fail its scope check. mapM collects the terms in order
    -- or propagates the first error.
    let terms ← arguments.getElems.toList.mapM (elabTerm scope)
    return .atom ⟨signature.name, terms⟩
  | `(q1Formula| ($body:q1Formula)) =>
    -- The parser already used the parentheses to group the tree.
    elabFormula relations scope body
  | `(q1Formula| $left:q1Formula ∧ $right:q1Formula) =>
    return .conj (← elabFormula relations scope left) (← elabFormula relations scope right)
  -- The grammar's ident+ requires one or more names. The splice captures
  -- the sequence the parser found.
  | `(q1Formula| ∃ $binders:ident*, $body:q1Formula) =>
    let names := binders.toList.map identifierName
    let formula ← elabFormula relations (names ++ scope) body
    -- The last name wraps the body first, leaving the first name outermost.
    return names.foldr Formula.exists formula
  | _ => throwErrorAt source "expected a conjunctive formula"

/-!
To see the two paths through `elabFormula`, we can run it with the
same declarations and initial scope for both inputs. The helper below
uses F0 declarations for `Works` and `Located` and supplies `["person"]`
as the initial scope. `CoreM` runs the elaborator. The `Except` result
lets `#eval` show either the formula it built or the diagnostic it raised.
-/

namespace Examples

private def readStaffFormula (source : TSyntax `q1Formula) : CoreM (Except String Formula) := do
  let relations ← F0.elabDeclaration {} (← `(f0Decl| def Works(person, org)))
  let relations ← F0.elabDeclaration relations (← `(f0Decl| def Located(org, country)))
  try
    return .ok (← elabFormula relations ["person"] source)
  catch error =>
    return .error (← error.toMessageData.toString)

/-!
In the first input, both term checks for `org` succeed. The result
has one `Formula.exists` around a `Formula.conj`, the same shape we
built by hand in §2.1.
-/

#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| ∃ org, Works(person, org) ∧ Located(org, "nz")))
-- Except.ok (LogicDsl.Q1.Formula.exists
--   "org"
--   (LogicDsl.Q1.Formula.conj
--     (LogicDsl.Q1.Formula.atom
--       { relation := "Works", arguments := [LogicDsl.Q1.Term.variable "person", LogicDsl.Q1.Term.variable "org"] })
--     (LogicDsl.Q1.Formula.atom
--       { relation := "Located", arguments := [LogicDsl.Q1.Term.variable "org", LogicDsl.Q1.Term.constant "nz"] })))

/-!
In the second input, the recursive call on `Located` has only
`person` in scope. The error comes from the identifier branch of
`elabTerm` when it checks `org`.
-/

#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| (∃ org, Works(person, org)) ∧ Located(org, "nz")))
-- Except.error "unbound variable 'org'"

/-!
What if the input supplies `person` but omits the workplace argument
to `Works`? We reach `F0.checkArity` with one argument, so elaboration
stops at the atom before it checks the term.
-/

#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| Works(person)))
-- Except.error "relation 'Works' expects 2 arguments, got 1"

end Examples

/-!
Elaboration has given us the formula we built by hand in §2.1.
We can now ask what happens when `person` gets a value. For Alice
or Ben, is there an `org` that makes both atoms hold in the facts?
-/

end LogicDsl.Q1
