import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.Q1S.AbstractSyntax
import LogicDsl.Logics.Relational.Q1S.Grammar
import LogicDsl.Utilities.Names
import LogicDsl.Utilities.Syntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Each atom's signature gives the required sort at each argument position.
A variable's first occurrence can supply its binder's sort. Conjunction
passes those constraints from left to right, and exiting a quantifier
removes the bindings it introduced.
-/

namespace LogicDsl.Q1S

open Lean
open LogicDsl.Utilities (distinctNames identifierName)

/-- Add a sort to the document vocabulary. -/
def declareSort (vocabulary : Vocabulary) (source : Ident) : CoreM Vocabulary := do
  let sort := identifierName source
  if vocabulary.sorts.contains sort then
    throwErrorAt source "sort '{sort}' is already declared"
  return { vocabulary with sorts := vocabulary.sorts.insert sort }

private def lookupSort (vocabulary : Vocabulary) (source : Ident) : CoreM SortName := do
  let sort := identifierName source
  unless vocabulary.sorts.contains sort do
    throwErrorAt source "unknown sort '{sort}'"
  return sort

/-- Give a named constant its sort for the rest of the document. -/
def declareConstant (vocabulary : Vocabulary) (source : Ident)
    (annotation : Ident) : CoreM Vocabulary := do
  let name := identifierName source
  if vocabulary.constants.contains name then
    throwErrorAt source "constant '{name}' is already declared"
  let sort ← lookupSort vocabulary annotation
  return { vocabulary with constants := vocabulary.constants.insert name sort }

def lookupRelation (vocabulary : Vocabulary) (source : Ident) : CoreM Relation := do
  let name := identifierName source
  let some relation := vocabulary.relations[name]?
    | throwErrorAt source "unknown relation '{name}'"
  return relation

private def lookupFactSignature (vocabulary : Vocabulary) (source : Ident) : CoreM Signature := do
  let relation ← lookupRelation vocabulary source
  if relation.body.isSome then
    throwErrorAt source "relation '{relation.signature.name}' has a formula body; atoms require a fact relation"
  return relation.signature

private def elabConstant (vocabulary : Vocabulary) (expected : SortName)
    (source : Ident) : CoreM String := do
  let name := identifierName source
  let some actual := vocabulary.constants[name]?
    | throwErrorAt source "undeclared constant '{name}'"
  unless actual == expected do
    throwErrorAt source "constant '{name}' has sort '{actual}', but this position requires '{expected}'"
  return name

private structure Binding where
  source : Ident
  sort : Option SortName

private def Binding.label (binding : Binding) : String :=
  identifierName binding.source

private def Binding.toParameter (binding : Binding) : CoreM Parameter := do
  let some sort := binding.sort
    | throwErrorAt binding.source "cannot infer a sort for '{binding.label}'; add a sort annotation"
  return ⟨binding.label, sort⟩

private def readParameter (source : TSyntax `q1sParameter) : CoreM (Ident × Option Ident) := do
  match source with
  | `(q1sParameter| $name:ident) => return (name, none)
  | `(q1sParameter| $name:ident : $sort:ident) => return (name, some sort)
  | _ => throwErrorAt source "expected a relation parameter"

private def readBinder (source : TSyntax `q1sBinder) : CoreM (Ident × Option Ident) := do
  match source with
  | `(q1sBinder| $name:ident) => return (name, none)
  | `(q1sBinder| ($name:ident : $sort:ident)) => return (name, some sort)
  | _ => throwErrorAt source "expected an existential binder"

private def elabBindings (vocabulary : Vocabulary) (binders : Array (Ident × Option Ident)) :
    CoreM (List Binding) := do
  let _ ← distinctNames (binders.map Prod.fst) fun name => m!"duplicate binder '{name}'"
  binders.toList.mapM fun (source, annotation) => do
    let sort ← annotation.mapM (lookupSort vocabulary)
    return { source, sort }

/-- Constrain the first visible binding for this name. -/
private def constrain (name : String) (expected : SortName) :
    List Binding → Except String (List Binding)
  | [] => .error s!"unbound variable '{name}'"
  | binding :: outer => do
    if binding.label != name then
      return binding :: (← constrain name expected outer)
    if let some actual := binding.sort then
      unless actual == expected do
        throw s!"variable '{name}' has sort '{actual}', but this position requires '{expected}'"
    return { binding with sort := some expected } :: outer

private def elabTerm (vocabulary : Vocabulary) (scope : List Binding) (expected : SortName)
    (source : TSyntax `q1Term) : CoreM (Q1.Term × List Binding) := do
  match source with
  | `(q1Term| $identifier:ident) =>
    let name := identifierName identifier
    if scope.any (·.label == name) then
      match constrain name expected scope with
      | .ok scope => return (.variable name, scope)
      | .error message => throwErrorAt identifier message
    else if vocabulary.constants.contains name then
      return (.constant (← elabConstant vocabulary expected identifier), scope)
    else
      throwErrorAt identifier "unbound variable or undeclared constant '{name}'"
  | `(q1Term| $literal:str) => throwErrorAt literal "use a declared constant name instead of a quoted string"
  | _ => throwErrorAt source "expected a constant or variable"

private def checkArity (signature : Signature) (source : Syntax) (count : Nat) : CoreM Unit :=
  F0.checkArity ⟨signature.name, signature.labels⟩ source count

private def elabFormula (vocabulary : Vocabulary) (scope : List Binding)
    (source : TSyntax `q1sFormula) : CoreM (Formula × List Binding) := do
  match source with
  | `(q1sFormula| $relation:ident ($arguments:q1Term,*)) =>
    let signature ← lookupFactSignature vocabulary relation
    let arguments := arguments.getElems
    checkArity signature source arguments.size
    let mut terms := #[]
    let mut scope := scope
    for (argument, parameter) in arguments.toList.zip signature.parameters do
      let (term, updatedScope) ← elabTerm vocabulary scope parameter.sort argument
      terms := terms.push term
      scope := updatedScope
    return (.atom ⟨signature.name, terms.toList⟩, scope)
  | `(q1sFormula| ($body:q1sFormula)) =>
    elabFormula vocabulary scope body
  | `(q1sFormula| $left:q1sFormula ∧ $right:q1sFormula) =>
    let (left, scope) ← elabFormula vocabulary scope left
    let (right, scope) ← elabFormula vocabulary scope right
    return (.conj left right, scope)
  | `(q1sFormula| ∃ $binders:q1sBinder*, $body:q1sFormula) =>
    let bindings ← elabBindings vocabulary (← binders.mapM readBinder)
    let (body, scope) ← elabFormula vocabulary (bindings ++ scope) body
    let parameters ← (scope.take bindings.length).mapM Binding.toParameter
    return (parameters.foldr Formula.exists body, scope.drop bindings.length)
  | _ => throwErrorAt source "expected a conjunctive formula"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Elaborate a formula with no free variables. -/
def elabClosedFormula (vocabulary : Vocabulary) (source : TSyntax `q1sFormula) : CoreM Formula := do
  let (formula, _) ← elabFormula vocabulary [] source
  return formula

/-- Check a header and its optional body before making the relation visible. -/
def elabRelation (vocabulary : Vocabulary) (source : TSyntax `q1sRelationDecl) : CoreM Vocabulary := do
  let `(q1sRelationDecl| def $relation:ident ($parameters:q1sParameter,*) $[:= $body:q1sFormula]?) := source
    | throwErrorAt source "expected a relation declaration"
  let name := identifierName relation
  if vocabulary.relations.contains name then
    throwErrorAt relation "relation '{name}' is already declared"
  let scope ← elabBindings vocabulary (← parameters.getElems.mapM readParameter)
  let (body, scope) ← match body with
    | none => pure (none, scope)
    | some source => do
      let (body, scope) ← elabFormula vocabulary scope source
      pure (some body, scope)
  let parameters ← scope.mapM Binding.toParameter
  let declaration : Relation := { signature := ⟨name, parameters⟩, body }
  return { vocabulary with relations := vocabulary.relations.insert name declaration }

/-- Check a ground fact before handing it to the shared fact store. -/
def elabFact (vocabulary : Vocabulary) (source : TSyntax `q1sFact) : CoreM F0.GroundAtom := do
  let `(q1sFact| $relation:ident ($arguments:ident,*)) := source
    | throwErrorAt source "expected a ground atom"
  let signature ← lookupFactSignature vocabulary relation
  let arguments := arguments.getElems
  checkArity signature source arguments.size
  let values ← (arguments.toList.zip signature.parameters).mapM fun (argument, parameter) =>
    elabConstant vocabulary parameter.sort argument
  return ⟨signature.name, values⟩

end LogicDsl.Q1S
