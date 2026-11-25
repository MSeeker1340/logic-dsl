import LogicDsl.Logics.Relational.F0.AbstractSyntax
import LogicDsl.Logics.Relational.F0.Grammar

/-!
# From surface syntax to an F0 abstract syntax tree

We can build an F0 atom by hand, and our [parser](./Grammar.lean) can read
`Works("alice", "lab")`. How do we get the same `GroundAtom` from the
syntax tree the parser gives us? We call this translation *elaboration*.
For a declaration, we recover the relation name and ordered labels to build
a `Signature`. For an atom, we turn the string literals into `Constant`
values and use the declared signature to check the resulting `GroundAtom`.
-/

namespace LogicDsl.F0

open Lean

/-- Read an F0 name from a parsed Lean identifier. Lean can attach scope marks
to a name to distinguish it from other Lean names. Our F0 context looks up the
author's spelling, so we remove those marks before converting the name to text. -/
private def identifierName (identifier : Ident) : String :=
  identifier.getId.eraseMacroScopes.toString

/-- Read a declaration and extend the context. The backtick in the input type
names the grammar category. Here `TSyntax` carries a tree tagged as an `f0Item`.
We use `CoreM` here so that Lean can report an error at the offending name.
On success the result is the extended F0 declaration context. -/
def elabDeclaration (context : Context) (item : TSyntax `f0Item) : CoreM Context := do
  match item with
  -- A quotation pattern starts with a backtick. Before the bar we select the
  -- grammar and after it we write the form to match. Each dollar sign binds
  -- part of the tree. In our example, $relation:ident captures Works and
  -- $labels:ident,* captures the comma-separated identifiers person and org.
  | `(f0Item| def $relation:ident ($labels:ident,*)) =>
    let name := identifierName relation
    -- getElems skips the commas. Reading each identifier in order yields ["person", "org"].
    let positionLabels := labels.getElems.toList.map identifierName
    let signature : Signature := { name := name, labels := positionLabels }
    match context.declare signature with
    | .ok extended => return extended
    -- Attach a duplicate-name error to the identifier the author can change.
    | .error message => throwErrorAt relation message
  -- A fact is also an f0Item and falls through to this branch.
  | _ => throwErrorAt item "expected a relation declaration"

/-!
In the example below the quotation appears to the right of `←`. Used as
an expression, it builds the parsed item that the pattern above takes
apart. Predict the signature that looking up `Works` will return.
-/

namespace Examples

def employmentContext : CoreM Context := do
  let declaration ← `(f0Item| def Works(person, org))
  elabDeclaration {} declaration

#eval show CoreM (Option Signature) from do
  let context ← employmentContext
  return context["Works"]?
-- Expected output: some { name := "Works", labels := ["person", "org"] }

end Examples

/-!
In `Works("alice", "lab")` the arguments are string literals. Each one
contributes a constant to the atom, in the order it was written. The same
translation gives `Works("alice")` just one constant. Once we have built
that atom, we can compare its argument count with the declared signature.
-/

def elabAtom (context : Context) (source : TSyntax `f0Atom) : CoreM GroundAtom := do
  match source with
  | `(f0Atom| $relation:ident ($arguments:str,*)) =>
    let name := identifierName relation
    -- getString decodes each quoted literal. Constant.mk wraps that string as an F0 name.
    let constants := arguments.getElems.toList.map fun argument =>
      Constant.mk argument.getString
    let atom : GroundAtom := { relation := name, arguments := constants }
    -- On some, bind the signature for use below. On none, take the error branch.
    let some signature := context[name]?
      | throwErrorAt relation "unknown relation '{name}'"
    -- A count mismatch concerns the whole application. Use its source span for the diagnostic.
    unless atom.fitsSignature signature do
      throwErrorAt source "relation '{name}' expects {signature.labels.length} arguments, got {constants.length}"
    return atom
  | _ => throwErrorAt source "expected a ground atom"

/-!
Run the same missing-argument example twice. Before the declaration we
expect an unknown name. After it we can say exactly which argument count
was expected. For this experiment we catch the diagnostic so that we can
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
-- Expected output: "unknown relation 'Works'"

#eval show CoreM String from do
  let context ← employmentContext
  tryIncompleteAtom context
-- Expected output: "relation 'Works' expects 2 arguments, got 1"

#eval show CoreM GroundAtom from do
  let context ← employmentContext
  let source ← `(f0Atom| Works("alice", "lab"))
  elabAtom context source
-- Expected output: { relation := "Works", arguments := [{ name := "alice" }, { name := "lab" }] }

end Examples

/-!
## The pattern behind `elabDeclaration` and `elabAtom`

Both functions take the F0 declaration context and a source node tagged
with its syntax category. The F0 context tells us which relations the
author has declared so far. The result type `CoreM α` describes a Lean
computation that can produce a value of type `α` or report a diagnostic
at the relevant source node.

Each function matches the syntax forms it handles, extracts their parts,
and uses them to build an F0 value. What should the caller receive?
`elabDeclaration` builds a `Signature` and returns the extended `Context`
so later items can use it. `elabAtom` consults that context and returns
the checked `GroundAtom`. A document elaborator can put these pieces
together by passing the context from a declaration to the next item.

The last example shows that the written atom elaborates to the one we
built by hand. The arity check tells us that this claim makes sense. To decide
whether it is true, we need to know which tuples belong to `Works`.
Continue with [checking and recording facts](./Facts.lean).
-/

end LogicDsl.F0
