import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
In F0, `elabAtom` took a declaration context and a parsed atom. It
looked up the relation's signature and checked the argument count
before returning a `GroundAtom`. We want the same interface for
elaborating Q1 formulas.
[F0's elaborator pattern](A-language-for-recording-facts/#Logic-DSLs-in-Lean--A-language-for-recording-facts--From-surface-syntax-to-an-abstract-syntax-tree--The-pattern-behind-___elabDeclaration___-and-___elabAtom___)

The signature still tells us which relation an atom names and how many
arguments it takes. What does it tell us about `org` in
`Located(org, "nz")`? Both formulas from the parser checks contain that
atom and use the same signature. In one, `∃ org` covers `Located`. In the
other, it covers only `Works`. With just `person` supplied from outside,
the occurrence of `org` in the second `Located` has no binding.

The *scope* at an occurrence is the collection of variable names
available there. A formula elaborator needs that collection as well as
the relation signatures. We package both in a `FormulaContext`.
The scope records names. Their values come later, when we test the formula.
-/

namespace LogicDsl.Q1

open Lean
open LogicDsl.Utilities (identifierName)

/-- The relation signatures and variable names available to a formula. -/
structure FormulaContext where
  relations : F0.Context
  scope : List String

/-!
The term elaborator needs only the scope. In `Located(org, "nz")`,
the `$identifier:ident` pattern captures `org`. A membership check
tells us whether it can become `Term.variable "org"` or whether we
should report an unbound variable at that identifier. The
`$literal:str` pattern turns `"nz"` directly into a constant. The
fallback reports an error if neither pattern matches the syntax.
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
With term elaboration in place, `elabFormula` can follow the F0
interface. It takes the context and the parsed syntax, and its
`CoreM` action returns a `Formula` or reports a diagnostic.
-/

/-- The formula denoted by the input in the given relation and variable contexts. -/
def elabFormula (context : FormulaContext)
    (source : TSyntax `q1Formula) : CoreM Formula := do
  match source with
  | `(q1Formula| $relation:ident ($arguments:q1Term,*)) =>
    let signature ← F0.lookupRelation context.relations relation
    -- getElems gives us the argument nodes in order, without the commas.
    F0.checkArity signature source arguments.getElems.size
    -- Each term can fail its scope check. mapM collects the terms in order
    -- or propagates the first error.
    let terms ← arguments.getElems.toList.mapM (elabTerm context.scope)
    return .atom ⟨signature.name, terms⟩
  | `(q1Formula| ($body:q1Formula)) =>
    -- The parser already used the parentheses to group the tree.
    elabFormula context body
  | `(q1Formula| $left:q1Formula ∧ $right:q1Formula) =>
    let leftFormula ← elabFormula context left
    let rightFormula ← elabFormula context right
    return .conj leftFormula rightFormula
  -- The grammar's ident+ requires one or more names. The splice captures
  -- the sequence the parser found.
  | `(q1Formula| ∃ $binders:ident*, $body:q1Formula) =>
    let names := binders.toList.map identifierName
    let bodyContext := { context with scope := names ++ context.scope }
    let formula ← elabFormula bodyContext body
    -- The last name wraps the body first, leaving the first name outermost.
    return names.foldr Formula.exists formula
  | _ => throwErrorAt source "expected a conjunctive formula"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply elabFormula.sizeOf_getArg_lt
    intro missing
    simp_all (config := { zetaDelta := true }) [Syntax.isOfKind, Syntax.getKind]
where
  sizeOf_getArg_lt (source : Syntax) (index : Nat)
      (present : source ≠ .missing) : sizeOf (source.getArg index) < sizeOf source := by
    cases source with
    | missing => contradiction
    | node info kind args =>
      by_cases inBounds : index < args.size
      · simp [Syntax.getArg, Array.getD, inBounds]
        have smaller := Array.sizeOf_getElem args index inBounds
        omega
      · cases info <;> simp [Syntax.getArg, Array.getD, inBounds] <;> omega
    | atom info value => cases info <;> simp [Syntax.getArg] <;> omega
    | ident info rawValue value preresolved => cases info <;> simp [Syntax.getArg] <;> omega

/-!
# How the context reaches each term

In the wider parse, elaboration starts at `∃ org` with `["person"]`
in scope. The existential branch builds `bodyContext` by adding
`org`, so the conjunction in its body passes `["org", "person"]`
to both atoms. Each atom uses `context.relations` for the signature
and `context.scope` for its terms.

In the shorter parse, the root is a conjunction. Its left call
reaches the quantifier and extends the scope for `Works`. Its right
call reaches `Located` with the original context, so `elabTerm`
sees only `["person"]` when it checks `org`.

# Why the walk terminates

Each recursive call follows a child of the parsed syntax. The
`context` can grow when we enter a binder, so it is the size of the
syntax, `sizeOf source.raw`, that decreases. The `termination_by`
clause names this measure.

A quotation capture gives us another `TSyntax` value tagged with
its category. The tag carries no proof about the size of the
captured child. When Lean compiles the pattern, it checks the
parent's syntax kind and retrieves children with `Syntax.getArg`.
The local lemma `sizeOf_getArg_lt` shows that an in-bounds child is
smaller than its parent's array of children, which is itself
smaller than the parent. If the index is out of bounds, `getArg`
returns `Syntax.missing`, which is smaller than any nonmissing parent.

The remaining obligation in `decreasing_by` is that the parent is
nonmissing. A successful kind check rules out `Syntax.missing`.
The pattern creates local names for the matched syntax, and
`zetaDelta` lets `simp_all` unfold them to use that kind check.

# Checking the two parses

The examples use the same F0 declarations for `Works` and `Located`
and the same initial scope, `["person"]`. The `Except` result lets
`#eval` show the formula on success or the diagnostic on rejection.
-/

namespace Examples

private def readStaffFormula (source : TSyntax `q1Formula) : CoreM (Except String Formula) := do
  let relations ← F0.elabDeclaration {} (← `(f0Decl| def Works(person, org)))
  let relations ← F0.elabDeclaration relations (← `(f0Decl| def Located(org, country)))
  let context : FormulaContext := { relations := relations, scope := ["person"] }
  try
    return .ok (← elabFormula context source)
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
