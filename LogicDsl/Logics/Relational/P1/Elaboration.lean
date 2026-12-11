import LogicDsl.Logics.Relational.F0.AbstractSyntax
import LogicDsl.Logics.Relational.P1.AbstractSyntax
import LogicDsl.Logics.Relational.P1.Grammar
import LogicDsl.Utilities.Names
import LogicDsl.Utilities.Syntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A clause draws its symbols from the declarations above it and its
variables from its own universal prefix. Consider
`∀ x t, Member(x, cons(x, t))`. We need to know that `Member` names a
predicate with two positions, that `cons` builds a term from two
arguments, and that the prefix supplies both `x` and `t`. Dropping `t`
from the prefix leaves the same tree of applications but makes its last
argument unbound.

For predicates we keep F0’s signatures. Querying `Member` will need both
output labels, in order. For constructors we only need the number of
positions to check an application. Both tables share a vocabulary, so a
declaration first checks that its name is free in both.
-/

namespace LogicDsl.P1

open Lean
open LogicDsl.Utilities (distinctNames identifierName)

/--
The vocabulary available at an item. Query labels belong to predicates.
-/
structure Context where
  predicates : F0.Context := {}
  constructors : Std.HashMap String Nat := {}

private def elabSymbolName (context : Context) (symbol : Ident) : CoreM
    String := do
  let name := identifierName symbol
  if context.predicates.contains name || context.constructors.contains
    name then
    throwErrorAt symbol "symbol '{name}' is already declared"
  return name

/-!
Both roles require distinct position labels. A predicate retains those
labels in declaration order. Once a constructor declaration passes the
same distinctness check, counting its labels gives us its arity.
-/

/--
Register a fresh symbol with the kind specified in its declaration.
-/
def elabDeclaration (context : Context) (source : TSyntax
    `p1Declaration) : CoreM Context := do
  let (header, isPredicate) ← match source with
    | `(p1Declaration| $header:f0Decl : Predicate) => pure (header,
      true)
    | `(p1Declaration| $header:f0Decl : Constructor) =>
      pure (header, false)
    | _ => throwErrorAt source
      "expected a predicate or constructor declaration"
  let `(f0Decl| def $symbol:ident ($labels:ident,*)) := header
    | throwErrorAt header
      "expected a declaration name and argument labels"
  let name ← elabSymbolName context symbol
  if isPredicate then
    let positions ← distinctNames labels.getElems fun label =>
      m!"duplicate position label '{label}' in predicate '{name}'"
    let signature : F0.Signature := { name, labels := positions }
    return { context with predicates :=
      context.predicates.insert name signature }
  else
    let positions ← distinctNames labels.getElems fun label =>
      m!"duplicate position label '{label}' in constructor '{name}'"
    return { context with constructors :=
      context.constructors.insert name positions.length }

def lookupPredicate (context : Context) (symbol : Ident) : CoreM
    F0.Signature := do
  let name := identifierName symbol
  if context.constructors.contains name then
    throwErrorAt symbol
      "'{name}' is a constructor, expected a predicate"
  let some signature := context.predicates[name]?
    | throwErrorAt symbol "unknown predicate '{name}'"
  return signature

private def lookupConstructor (context : Context) (symbol : Ident) :
    CoreM Nat := do
  let name := identifierName symbol
  if context.predicates.contains name then
    throwErrorAt symbol
      "'{name}' is a predicate, expected a constructor"
  let some arity := context.constructors[name]?
    | throwErrorAt symbol "unknown constructor '{name}'"
  return arity

/-!
The position of an application selects the lookup. Inside a term,
`Member(x, t)` would fail constructor lookup even though the name is
declared. Once `cons` passes that check, we descend into its arguments
with the same variable scope. Lean needs to know that following an
argument makes progress. The parser stores the arguments inside a list
node. `attach` keeps each argument’s membership proof, and the size
lemmas from the Utilities appendix show the argument is smaller than
that node and hence smaller than the whole application. In the parser’s
application node, the name and opening parenthesis precede the list, so
the list is child 2 counting from zero. `getSepElems` extracts the
argument nodes between commas. The recursive call wraps each raw node as
a `p1Term`.
-/

/-- Check a term's variable scope and every constructor application. -/
def elabTerm (context : Context) (scope : List String) (source : TSyntax
    `p1Term) :
    CoreM (Term String) := do
  match source with
  | `(p1Term| $term:q1Term) =>
    match term with
    | `(q1Term| $literal:str) => return .literal literal.getString
    | `(q1Term| $identifier:ident) =>
      let name := identifierName identifier
      unless scope.contains name do
        throwErrorAt identifier "unbound variable '{name}'"
      return .variable name
    | _ => throwErrorAt term "expected a literal or variable"
  | `(p1Term| $symbol:ident ($arguments:p1Term,*)) =>
    let name := identifierName symbol
    let arity ← lookupConstructor context symbol
    let arguments := arguments.elemsAndSeps.getSepElems
    unless arguments.size == arity do
      throwErrorAt source
        (m!"constructor '{name}' expects {arity} arguments, " ++
         m!"got {arguments.size}")
    let terms ← arguments.toList.attach.mapM fun argument =>
      elabTerm context scope ⟨argument.val⟩
    return .constructor name terms
  | _ => throwErrorAt source
    "expected a literal, variable, or constructor application"
termination_by sizeOf source.raw
decreasing_by
  apply Nat.lt_trans (m := sizeOf (source.raw.getArg 2))
  · apply Utilities.sizeOf_sepElem_lt
    simpa only [Array.mem_toList_iff, Syntax.getSepArgs, arguments]
      using argument.property
  · exact Utilities.sizeOf_getArg_lt_of_kind (by assumption) (by decide)

/-!
At the root of an atom we look up a predicate and check the number of
terms against its labels. Reading a conjunction repeats this check on
each atom in source order. For the recursive membership rule, the scope
for the premise also covers the head. The `t` in the premise
names the same list as the tail in the conclusion.
-/

def elabAtom (context : Context) (scope : List String) (source : TSyntax
    `p1Atom) :
    CoreM (Atom String) := do
  let `(p1Atom| $symbol:ident ($arguments:p1Term,*)) := source
    | throwErrorAt source "expected a predicate application"
  let signature ← lookupPredicate context symbol
  let arguments := arguments.getElems
  unless arguments.size == signature.labels.length do
    throwErrorAt source
      (m!"predicate '{signature.name}' expects " ++
       m!"{signature.labels.length} arguments, got {arguments.size}")
  let terms ← arguments.toList.mapM (elabTerm context scope)
  return { predicate := signature.name, arguments := terms }

def elabBody (context : Context) (scope : List String) (source : TSyntax
    `p1Body) :
    CoreM (List (Atom String)) := do
  match source with
  | `(p1Body| $atom:p1Atom) => return [← elabAtom context scope atom]
  | `(p1Body| $atom:p1Atom ∧ $rest:p1Body) =>
    let premise ← elabAtom context scope atom
    return premise :: (← elabBody context scope rest)
  | _ => throwErrorAt source "expected a nonempty conjunction of atoms"
termination_by sizeOf source.raw
decreasing_by
  apply Utilities.sizeOf_getArg_lt_of_kind
  · assumption
  · decide

/-!
An omitted prefix gives an empty scope. With an explicit prefix, the
same list of binders checks the premise and the head, so every
occurrence of `t` in the recursive clause refers to its one binder.
After checking, we keep the occurrences in the clause.
-/

/-- Elaborate a fact or rule against the vocabulary declared so far. -/
def elabClause (context : Context) (source : TSyntax `p1Clause) : CoreM
    Clause := do
  match source with
  | `(p1Clause| $[∀ $binders:ident*,]? $head:p1Atom) =>
    let scope ← distinctNames (binders.getD #[]) fun name =>
      m!"duplicate clause binder '{name}'"
    return { premises := [], head := ← elabAtom context scope head }
  | `(p1Clause| $[∀ $binders:ident*,]? $body:p1Body → $head:p1Atom) =>
    let scope ← distinctNames (binders.getD #[]) fun name =>
      m!"duplicate clause binder '{name}'"
    let premises ← elabBody context scope body
    return { premises, head := ← elabAtom context scope head }
  | _ => throwErrorAt source "expected a fact or a positive rule"

/-!
Each call to `elabClause` builds a new scope. Two clauses may both bind
`x`, and a binder may go unused. Within one clause all occurrences of
its `x` share a name. The next question arises when a goal from one
clause meets the head of another. Which replacements will make the two
atoms equal?
-/

end LogicDsl.P1
