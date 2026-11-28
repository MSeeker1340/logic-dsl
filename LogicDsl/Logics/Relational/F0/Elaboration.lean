import LogicDsl.Utilities.Names
import LogicDsl.Logics.Relational.F0.AbstractSyntax
import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
We can build an F0 atom by hand, and our parser can read
`Works("alice", "lab")`. How do we get the same `GroundAtom` from the
syntax tree the parser gives us? We call this translation *elaboration*.
For a declaration, we recover the relation name and ordered labels to build
a `Signature`. For an atom, we read the object names from its string
literals and use the declared signature to check the argument count.
-/

namespace LogicDsl.F0

open Lean

/-!
`Utilities.identifierName` reads the author's spelling from a Lean
identifier, discarding the scope marks that Lean uses for its own names.
`Utilities.distinctNames` reads labels in the order they were written and
reports a duplicate at its second occurrence. These are shared utilities.
Their results give us the names and labels for the declaration.
-/

open LogicDsl.Utilities (identifierName distinctNames)

/-- The context extended with the parsed declaration. The backtick in the input type
names the grammar category. Here `TSyntax` carries a tree tagged as an `f0Decl`.
We use `CoreM` here so that Lean can report an error at the offending name.
On success the result is the extended F0 declaration context. -/
def elabDeclaration (context : Context) (source : TSyntax `f0Decl) : CoreM Context := do
  match source with
  -- A quotation pattern starts with a backtick. Before the bar we select the
  -- grammar and after it we write the form to match. Each dollar sign binds
  -- part of the tree. In our example, $relation:ident captures Works and
  -- $labels:ident,* captures the comma-separated identifiers person and org.
  -- temporary: In pattern position, Lean compiles the quotation into
  -- kind checks and child extraction on `source.raw`, binding the captures
  -- from the existing syntax tree.
  | `(f0Decl| def $relation:ident ($labels:ident,*)) =>
    let name := identifierName relation
    -- Label order determines position. A duplicate is reported at its second occurrence.
    let positionLabels ← distinctNames labels.getElems fun position =>
      m!"duplicate position label '{position}' in relation '{name}'"
    let signature : Signature := { name := name, labels := positionLabels }
    match context.declare signature with
    | .ok extended => return extended
    -- The duplicate-name error points to the offending identifier.
    -- temporary: `throwErrorAt` takes the source range from the identifier's
    -- syntax and the diagnostic text from `message`.
    | .error message => throwErrorAt relation message
  | _ => throwErrorAt source "expected a relation declaration"

-- temporary: The quotation gives the identifier the current source reference,
-- so Lean locates the duplicate-declaration error at `#eval`.
/--
@ +1:0...5
error: relation 'Works' is already declared
-/
#guard_msgs (positions := true) in
#eval show CoreM Context from do
  let declaration ← `(f0Decl| def Works(person, org))
  let context ← elabDeclaration {} declaration
  elabDeclaration context declaration

-- temporary: The guard consumes the checked diagnostic. This `#eval` returns
-- its text as a value so the InfoView displays it.
#eval show CoreM String from do
  let declaration ← `(f0Decl| def Works(person, org))
  let context ← elabDeclaration {} declaration
  try
    let _ ← elabDeclaration context declaration
    return "accepted"
  catch error =>
    error.toMessageData.toString
-- "relation 'Works' is already declared"

/-!
In the example below the quotation appears to the right of `←`. Used as
an expression, it builds the parsed declaration that the pattern above takes
apart. Which signature should a lookup of `Works` return?
-/

namespace Examples

def employmentContext : CoreM Context := do
  -- temporary: In expression position this quotation has type
  -- `CoreM (TSyntax `f0Decl)`. It uses the current source reference and
  -- macro scope to build the tree. `←` binds the resulting syntax.
  let declaration ← `(f0Decl| def Works(person, org))
  elabDeclaration {} declaration

-- temporary: `#eval` runs this `CoreM` action in Lean's current environment.
-- `←` binds the resulting context. `return` wraps the optional lookup result
-- in `CoreM` for `#eval` to display.
#eval show CoreM (Option Signature) from do
  let context ← employmentContext
  return context["Works"]?
-- some { name := "Works", labels := ["person", "org"] }

end Examples

/-- The signature registered for the written relation name, with a diagnostic if it is absent. -/
def lookupRelation (context : Context) (relation : Ident) : CoreM Signature := do
  let name := identifierName relation
  -- A missing signature produces a diagnostic at the relation name.
  let some signature := context[name]?
    | throwErrorAt relation "unknown relation '{name}'"
  return signature

/-- An arity check against the declared signature. -/
def checkArity (signature : Signature) (source : Syntax) (argumentCount : Nat) : CoreM Unit := do
  unless argumentCount == signature.labels.length do
    throwErrorAt source "relation '{signature.name}' expects {signature.labels.length} arguments, got {argumentCount}"

/-!
In `Works("alice", "lab")` the arguments are string literals. Each one
contributes a constant to the atom, in the order it was written. The same
translation gives `Works("alice")` just one constant. Once we have built
that atom, we can compare its argument count with the declared signature.
-/

def elabAtom (context : Context) (source : TSyntax `f0Atom) : CoreM GroundAtom := do
  match source with
  | `(f0Atom| $relation:ident ($arguments:str,*)) =>
    let signature ← lookupRelation context relation
    let names := arguments.getElems.toList.map TSyntax.getString
    checkArity signature source names.length
    return { relation := signature.name, arguments := names }
  | _ => throwErrorAt source "expected a ground atom"

/-!
The same incomplete atom gives different diagnostics according to
whether the relation has been declared. Before the declaration the
name is unknown. After it the signature gives the expected argument
count. For this experiment we catch the diagnostic so that we can
read its text in the output of `#eval`.
-/

namespace Examples

private def tryIncompleteAtom (context : Context) : CoreM String := do
  let source ← `(f0Atom| Works("alice"))
  try
    let _ ← elabAtom context source
    return "accepted"
  catch error =>
    error.toMessageData.toString

#eval tryIncompleteAtom {}
-- "unknown relation 'Works'"

#eval show CoreM String from do
  let context ← employmentContext
  tryIncompleteAtom context
-- "relation 'Works' expects 2 arguments, got 1"

#eval show CoreM GroundAtom from do
  let context ← employmentContext
  let source ← `(f0Atom| Works("alice", "lab"))
  elabAtom context source
-- { relation := "Works", arguments := ["alice", "lab"] }

end Examples

/-!
# The pattern behind `elabDeclaration` and `elabAtom`

Both functions take the F0 declaration context and a source node tagged
with its syntax category. The F0 context tells us which relations the
author has declared so far. The result type `CoreM α` describes a Lean
computation that can produce a value of type `α` or report a diagnostic
at the relevant source node.

Each function matches the syntax forms it handles, extracts their parts,
and uses them to build an F0 value. What should the caller receive?
`elabDeclaration` builds a `Signature` and returns the extended `Context`
so later items can use it. `elabAtom` consults that context and returns
the checked `GroundAtom`. The top-level `elabDocument`
uses both results as it works through the items of a block.

The last example shows that the written atom elaborates to the one we
built by hand. The arity check tells us that this claim makes sense. To decide
whether it is true, we need to know which tuples belong to `Works`.
That leads to the meaning of recording and checking a fact.
-/

end LogicDsl.F0
