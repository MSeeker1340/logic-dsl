import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Grammar
import LogicDsl.Utilities.Syntax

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
  signatures : F0.Context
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
def elabTerm (scope : List String) (source : TSyntax `q1Term) : CoreM Term := do
  match source with
  | `(q1Term| $literal:str) => return .constant literal.getString
  | `(q1Term| $identifier:ident) =>
    let name := identifierName identifier
    unless scope.contains name do
      throwErrorAt identifier "unbound variable '{name}'"
    return .variable name
  | _ => throwErrorAt source "expected a constant or variable"

/-- Check the atom's signature, arity, and variable scope. -/
def elabAtom (context : FormulaContext) (source : TSyntax `q1Atom) : CoreM Atom := do
  let `(q1Atom| $relation:ident ($arguments:q1Term,*)) := source
    | throwErrorAt source "expected an atom"
  let signature ← F0.lookupRelation context.signatures relation
  -- getElems gives us the argument nodes in order, without the commas.
  F0.checkArity signature source arguments.getElems.size
  -- Each term can fail its scope check. mapM collects the terms in order
  -- or propagates the first error.
  -- temporary: `List.mapM` fixes the `List` shape and is generic in the
  -- effect monad. Here it traverses a `List (TSyntax `q1Term)` with
  -- `elabTerm context.scope : TSyntax `q1Term → CoreM Term`. The resulting
  -- `CoreM (List Term)` action runs each term action from left to right.
  -- The tail-recursive loop prepends results to `bs : List Term` and
  -- reverses `bs` once at the end.
  let terms ← arguments.getElems.toList.mapM (elabTerm context.scope)
  return ⟨signature.name, terms⟩

/-- The formula denoted by the input in the given relation and variable contexts. -/
def elabFormula (context : FormulaContext) (source : TSyntax `q1Formula) : CoreM Formula := do
  match source with
  | `(q1Formula| $atom:q1Atom) =>
    return .atom (← elabAtom context atom)
  | `(q1Formula| ($body:q1Formula)) =>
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
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-!
# How the context reaches each term

In the wider parse, elaboration starts at `∃ org` with `["person"]`
in scope. The existential branch builds `bodyContext` by adding
`org`, so the conjunction in its body passes `["org", "person"]`
to both atoms. Each atom uses `context.signatures` for the signature
and `context.scope` for its terms.

In the shorter parse, the root is a conjunction. Its left call
reaches the quantifier and extends the scope for `Works`. Its right
call reaches `Located` with the original context, so `elabTerm`
sees only `["person"]` when it checks `org`.

# Why the walk terminates

Lean uses definitions in proofs as well as in programs. A term of
type `False` is a proof of a contradiction. If Lean accepted
`def loop : False := loop`, the name `loop` would already have that
type, even though evaluating it would run forever. Lean therefore
requires ordinary recursive definitions to terminate.

Each recursive call follows a child of the parsed syntax. The
`context` can grow when we enter a binder, so it is the size of the
syntax, `sizeOf source.raw`, that decreases. The `termination_by`
clause names this measure.

The proof uses the kind check that a quotation pattern performs
before it extracts a child. That check lets us apply a general
syntax-size lemma. Its proof is in the appendix.
[Smaller syntax children](Utilities/#Logic-DSLs-in-Lean--Utilities--Smaller-syntax-children)

# Checking the two parses

The examples use the same F0 declarations for `Works` and `Located`
and the same initial scope, `["person"]`. The `Except` result lets
`#eval` show the formula on success or the diagnostic on rejection.
-/

namespace Examples

private def readStaffFormula (source : TSyntax `q1Formula) : CoreM (Except String Formula) := do
  let signatures ← F0.elabDeclaration {} (← `(f0Decl| def Works(person, org)))
  let signatures ← F0.elabDeclaration signatures (← `(f0Decl| def Located(org, country)))
  let context : FormulaContext := { signatures, scope := ["person"] }
  try
    return .ok (← elabFormula context source)
  catch error =>
    return .error (← error.toMessageData.toString)

/-!
In the first input, both term checks for `org` succeed. The result
has one `Formula.exists` around a `Formula.conj`, the same shape we
built by hand in §2.1.
-/

-- temporary: The inline `←` builds the quoted syntax in `CoreM` before
-- passing it to `readStaffFormula`. `#eval` runs the action and displays
-- the inner `Except` value, including any diagnostic caught by the helper.
#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| ∃ org, Works(person, org) ∧ Located(org, "nz")))

/-!
```
Except.ok (LogicDsl.Q1.Formula.exists
  "org"
  (LogicDsl.Q1.Formula.conj
    (LogicDsl.Q1.Formula.atom
      { relation := "Works", arguments := [LogicDsl.Q1.Term.variable "person", LogicDsl.Q1.Term.variable "org"] })
    (LogicDsl.Q1.Formula.atom
      { relation := "Located", arguments := [LogicDsl.Q1.Term.variable "org", LogicDsl.Q1.Term.constant "nz"] })))
```
-/

/-!
In the second input, the recursive call on `Located` has only
`person` in scope. The error comes from the identifier branch of
`elabTerm` when it checks `org`.
-/

#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| (∃ org, Works(person, org)) ∧ Located(org, "nz")))

/-!
```
Except.error "unbound variable 'org'"
```
-/

/-!
What if the input supplies `person` but omits the workplace argument
to `Works`? We reach `F0.checkArity` with one argument, so elaboration
stops at the atom before it checks the term.
-/

#eval show CoreM (Except String Formula) from do
  readStaffFormula (← `(q1Formula| Works(person)))

/-!
```
Except.error "relation 'Works' expects 2 arguments, got 1"
```
-/

end Examples

/-- Declared relation signatures and the bodies of formula-defined relations. -/
structure DefinitionContext where
  signatures : F0.Context := {}
  definitions : Std.HashMap String Formula := {}

/-- Signatures of relations represented by tuples in the fact set used for evaluation. -/
def DefinitionContext.tupleSignatures (context : DefinitionContext) : F0.Context :=
  context.signatures.filter fun name _ => !context.definitions.contains name

/-- Check a definition's header against all declared signatures and its body against the
signatures available to formula atoms. Return the extended signatures and the checked definition. -/
def elabDefinition (signatures tupleSignatures : F0.Context)
    (source : TSyntax `q1Definition) : CoreM (F0.Context × F0.Signature × Formula) := do
  let `(q1Definition| $header:f0Decl := $formula:q1Formula) := source
    | throwErrorAt source "expected a relation definition"
  let `(f0Decl| def $relation:ident ($_:ident,*)) := header
    | throwErrorAt header "expected a relation signature"
  let signatures ← F0.elabDeclaration signatures header
  let signature ← F0.lookupRelation signatures relation
  let body ← elabFormula { signatures := tupleSignatures, scope := signature.labels } formula
  return (signatures, signature, body)

/-- Extend the context with a checked formula definition. -/
def DefinitionContext.elabDefinition (context : DefinitionContext)
    (source : TSyntax `q1Definition) : CoreM DefinitionContext := do
  let (signatures, signature, body) ← Q1.elabDefinition context.signatures context.tupleSignatures source
  return { signatures, definitions := context.definitions.insert signature.name body }

/-!
We have recovered the formula we built by hand in §2.1. What will the
`dsl` elaborator need to answer a request about it? Given Alice or Ben
for `person`, it needs a test for whether some `org` makes both atoms
hold in the recorded facts.
-/

end LogicDsl.Q1
