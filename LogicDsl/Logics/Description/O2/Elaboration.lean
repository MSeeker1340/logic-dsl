import LogicDsl.Logics.Description.O1.Elaboration
import LogicDsl.Logics.Description.O2.AbstractSyntax
import LogicDsl.Logics.Description.O2.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O2

open Lean

structure Context where
  terminology : O1.Context := {}
  individuals : List String := []

def elabIndividual (context : Context) (source : Ident) : CoreM Context
    := do
  let name := Utilities.identifierName source
  if context.terminology.contains name || context.individuals.contains
    name then
    throwErrorAt source "duplicate declaration '{name}'"
  return { context with individuals := name :: context.individuals }

def elabDeclaration (context : Context) (source : TSyntax `o1Decl) :
    CoreM Context := do
  let terminology ← O1.elabDeclaration context.terminology source
  if let some name := context.individuals.find? terminology.contains
    then
    throwErrorAt source "duplicate declaration '{name}'"
  return { context with terminology }

private def lookupIndividual (context : Context) (source : Ident) :
    CoreM String := do
  let name := Utilities.identifierName source
  unless context.individuals.contains name do
    throwErrorAt source "unknown individual '{name}'"
  return name

def elabSentence (context : Context) (source : TSyntax `o2Sentence) :
    CoreM Sentence := do
  match source with
  | `(o2Sentence| $inclusion:o1Inclusion) =>
    return .inclusion (← O1.elabInclusion context.terminology inclusion)
  | `(o2Sentence| $concept:o1Concept($name:ident)) =>
    return .instanceOf (← lookupIndividual context name)
      (← O1.elabConcept context.terminology concept)
  | `(o2Sentence| $role:ident($subject:ident, $object:ident)) =>
    return .related (← O1.lookupRole context.terminology role
      (Utilities.identifierName role))
      (← lookupIndividual context subject) (← lookupIndividual context
        object)
  | _ => throwErrorAt source "expected an O2 sentence"

end LogicDsl.O2
