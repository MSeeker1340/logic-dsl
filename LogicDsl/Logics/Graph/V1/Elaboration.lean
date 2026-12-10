import LogicDsl.Logics.Graph.G1.Elaboration
import LogicDsl.Logics.Graph.V1.AbstractSyntax
import LogicDsl.Logics.Graph.V1.Grammar
import LogicDsl.Utilities.Syntax

set_option doc.verso true

namespace LogicDsl.V1

open Lean
open LogicDsl.Utilities (distinctNames identifierName
  sizeOf_getArg_lt_of_kind)

structure Context where
  input : G1.Context := {}
  predicates : Std.HashMap String Predicate := {}

private def elabTerm (scope : List String) (source : TSyntax `g1Node) :
    CoreM Term := do
  match source with
  | `(g1Node| $name:str) => return .named name.getString
  | `(g1Node| $binder:ident) =>
    let name := identifierName binder
    unless scope.contains name do
      throwErrorAt binder "unbound validation variable '{name}'"
    return .variable name
  | _ => throwErrorAt source "expected a validation term"

private def elabAtom (context : G1.Context) (scope : List String)
    (source : TSyntax `g1Triple) : CoreM Formula := do
  match source with
  | `(g1Triple| $relation:ident($subject:g1Node, $property:str,
    $object:g1Node)) =>
    let _ ← context.lookupRelation relation
    return .atom (← elabTerm scope subject) property.getString (←
      elabTerm scope object)
  | _ => throwErrorAt source "expected a validation atom"

private def elabFormula (context : G1.Context) (scope : List String)
    (source : TSyntax `v1Formula) : CoreM Formula := do
  match source with
  | `(v1Formula| $atom:g1Triple) => elabAtom context scope atom
  | `(v1Formula| ($body:v1Formula)) => elabFormula context scope body
  | `(v1Formula| $left:v1Formula ∧ $right:v1Formula) =>
    return .and (← elabFormula context scope left) (← elabFormula
      context scope right)
  | `(v1Formula| $left:v1Formula → $right:v1Formula) =>
    return .implies (← elabFormula context scope left) (← elabFormula
      context scope right)
  | `(v1Formula| ∃ $binder:ident, $body:v1Formula) =>
    let name := identifierName binder
    return .existsNode name (← elabFormula context (name :: scope) body)
  | _ => throwErrorAt source "expected a validation formula"
termination_by sizeOf source.raw
decreasing_by
  all_goals exact sizeOf_getArg_lt_of_kind (by assumption) (by decide)

def Context.checkNewName (context : Context) (source : Ident) : CoreM
    String := do
  let name := identifierName source
  if context.predicates.contains name || context.input.hasName name then
    throwErrorAt source "name '{name}' is already declared"
  return name

def elabDefinition (context : Context) (source : TSyntax `v1Definition)
    : CoreM Context := do
  match source with
  | `(v1Definition| def $name:ident($parameters:ident,*) :=
    $body:v1Formula) =>
    let name ← context.checkNewName name
    let labels ← distinctNames parameters.getElems (fun label =>
      m!"duplicate parameter '{label}'")
    let formula ← elabFormula context.input labels body
    return { context with predicates :=
      context.predicates.insert name ⟨labels, formula⟩ }
  | _ => throwErrorAt source "expected a validation predicate"

end LogicDsl.V1
