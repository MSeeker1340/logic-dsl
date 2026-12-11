import LogicDsl.Logics.Graph.G1.AbstractSyntax
import LogicDsl.Logics.Graph.G1.Grammar
import LogicDsl.Utilities.Names

set_option doc.verso true

/-!
Name resolution ties a bare handle to the blank node declared earlier
in the same document. The context keeps those handles alongside the
triples accumulated so far. It has room for one triple relation,
initially absent. The relation identifier and blank handles share a
declaration namespace. Quoted endpoints elaborate directly to named
nodes, and bare endpoints need a lookup in the list of blank handles.
-/
namespace LogicDsl.G1

open Lean
open LogicDsl.Utilities (distinctNames identifierName)

/-- The vocabulary and triples introduced so far in this document. -/
structure Context where
  relation : Option (String × List String) := none
  blanks : List String := []
  graph : Graph := {}

def Context.hasName (context : Context) (name : String) : Bool :=
  context.blanks.contains name || context.relation.any (fun relation =>
    relation.1 == name)

/-!
Q2 and V1 add their own definitions. They use {lit}`declaredName` to
check G1 declaration names against those additional definitions.
-/
/--
The identifier introduced by a graph declaration, if this item makes
one.
-/
def declaredName (item : TSyntax `g1Item) : Option Ident :=
  match item with
  | `(g1Item| def $name:ident) => some name
  | `(g1Item| def $name:ident($_:ident,*)) => some name
  | _ => none

def Context.lookupRelation (context : Context) (source : Ident) : CoreM
    (List String) := do
  let name := identifierName source
  if let some (declared, labels) := context.relation then
    if name == declared then return labels
  throwErrorAt source "unknown graph relation '{name}'"

def elabNode (context : Context) (source : TSyntax `g1Node) : CoreM Node
    := do
  match source with
  | `(g1Node| $name:str) => return .named name.getString
  | `(g1Node| $handle:ident) =>
    let name := identifierName handle
    unless context.blanks.contains name do
      throwErrorAt handle "unknown blank node '{name}'"
    return .blank name
  | _ => throwErrorAt source "expected a graph node"

def elabTriple (context : Context) (source : TSyntax `g1Triple) : CoreM
    Triple := do
  match source with
  | `(g1Triple| $relation:ident($subject:g1Node, $property:str,
    $object:g1Node)) =>
    let _ ← context.lookupRelation relation
    return ⟨← elabNode context subject, property.getString, ←
      elabNode context object⟩
  | _ => throwErrorAt source "expected a graph triple"

/-!
Elaborating an input either extends the vocabulary or adds a triple.
Alongside the declaration checks, we verify that the relation has
three distinct labels. The names utility from the appendix reads
identifiers and checks label uniqueness. Once a triple has a known
relation and resolved endpoints, set insertion records it.
-/
def elabInput (context : Context) (source : TSyntax `g1Input) : CoreM
    Context := do
  match source with
  | `(g1Input| def $name:ident($arguments:ident,*)) =>
    let relation := identifierName name
    if context.relation.isSome then
      throwErrorAt name
        "a graph document declares only one triple relation"
    if context.blanks.contains relation then
      throwErrorAt name "name '{relation}' is already declared"
    let labels ← distinctNames arguments.getElems (fun label =>
      m!"duplicate label '{label}'")
    unless labels.length == 3 do
      throwErrorAt name
        "a graph relation needs exactly three position labels"
    return { context with relation := some (relation, labels) }
  | `(g1Input| def $handle:ident) =>
    let name := identifierName handle
    if context.hasName name then
      throwErrorAt handle "name '{name}' is already declared"
    return { context with blanks := name :: context.blanks }
  | `(g1Input| $triple:g1Triple) =>
    return { context with graph := context.graph.insert (← elabTriple
      context triple) }
  | _ => throwErrorAt source "unrecognized graph input"

/-!
With a context update for each input, we can walk through a whole
document and answer a request wherever it occurs.
-/
end LogicDsl.G1
