import LogicDsl.Logics.Relational.F0.AbstractSyntax
import LogicDsl.Logics.Relational.P1.AbstractSyntax
import LogicDsl.Logics.Relational.P1.Grammar
import LogicDsl.Utilities.Names
import LogicDsl.Utilities.Syntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
The annotation determines whether a symbol is a predicate or a
constructor. Both kinds share one vocabulary of names. Predicate labels
name query outputs, and constructor labels determine arity. A clause's
universal prefix puts the same variables in scope for all of its atoms.

The parsed constructor arguments share a list node. `attach` gives each
argument a proof that it belongs to the list. Lean checks that the
argument is smaller than the list node, which is itself smaller than the
application.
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

end LogicDsl.P1
