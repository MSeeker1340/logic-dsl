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

/-- Elaborate a sort declaration into the document context. -/
def elabSortDeclaration (context : Context) (source : Ident) : CoreM
    Context := do
  let sort := identifierName source
  if context.sorts.contains sort then
    throwErrorAt source "sort '{sort}' is already declared"
  return { context with sorts := context.sorts.insert sort }

private def lookupSort (context : Context) (source : Ident) : CoreM
    SortName := do
  let sort := identifierName source
  unless context.sorts.contains sort do
    throwErrorAt source "unknown sort '{sort}'"
  return sort

/-- Elaborate a constant declaration into the document context. -/
def elabConstantDeclaration (context : Context) (source : Ident)
    (annotation : Ident) : CoreM Context := do
  let name := identifierName source
  if context.constants.contains name then
    throwErrorAt source "constant '{name}' is already declared"
  let sort ← lookupSort context annotation
  return { context with constants :=
    context.constants.insert name sort }

def lookupRelation (context : Context) (source : Ident) : CoreM Relation
    := do
  let name := identifierName source
  let some relation := context.relations[name]?
    | throwErrorAt source "unknown relation '{name}'"
  return relation

private def lookupFactSignature (context : Context) (source : Ident) :
    CoreM Signature := do
  let relation ← lookupRelation context source
  if relation.body.isSome then
    throwErrorAt source
      (m!"relation '{relation.signature.name}' has a formula body; " ++
       m!"atoms require a fact relation")
  return relation.signature

private def elabConstantTerm (context : Context) (expected : SortName)
    (source : Ident) : CoreM String := do
  let name := identifierName source
  let some actual := context.constants[name]?
    | throwErrorAt source "undeclared constant '{name}'"
  unless actual == expected do
    throwErrorAt source
      (m!"constant '{name}' has sort '{actual}', " ++
       m!"but this position requires '{expected}'")
  return name

private structure Binding where
  source : Ident
  sort : Option SortName

private def Binding.label (binding : Binding) : String :=
  identifierName binding.source

private def Binding.toParameter (binding : Binding) : CoreM Parameter :=
    do
  let some sort := binding.sort
    | throwErrorAt binding.source
      "cannot infer a sort for '{binding.label}'; add a sort annotation"
  return ⟨binding.label, sort⟩

private def elabParameter (source : TSyntax `q1sParameter) : CoreM
    (Ident × Option Ident) := do
  match source with
  | `(q1sParameter| $name:ident) => return (name, none)
  | `(q1sParameter| $name:ident : $sort:ident) => return (name, some
    sort)
  | _ => throwErrorAt source "expected a relation parameter"

private def elabBinder (source : TSyntax `q1sBinder) : CoreM (Ident ×
    Option Ident) := do
  match source with
  | `(q1sBinder| $name:ident) => return (name, none)
  | `(q1sBinder| ($name:ident : $sort:ident)) => return (name, some
    sort)
  | _ => throwErrorAt source "expected an existential binder"

private def resolveBindings (context : Context) (binders : Array (Ident
    × Option Ident)) :
    CoreM (List Binding) := do
  let _ ← distinctNames (binders.map Prod.fst) fun name =>
    m!"duplicate binder '{name}'"
  binders.toList.mapM fun (source, annotation) => do
    let sort ← annotation.mapM (lookupSort context)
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
        throw
          (s!"variable '{name}' has sort '{actual}', " ++
           s!"but this position requires '{expected}'")
    return { binding with sort := some expected } :: outer

private def elabTerm (context : Context) (scope : List Binding)
    (expected : SortName)
    (source : TSyntax `q1sTerm) : CoreM (Q1.Term × List Binding) := do
  match source with
  | `(q1sTerm| $identifier:ident) =>
    let name := identifierName identifier
    if scope.any (·.label == name) then
      match constrain name expected scope with
      | .ok scope => return (.variable name, scope)
      | .error message => throwErrorAt identifier message
    else if context.constants.contains name then
      return (.constant (← elabConstantTerm context expected
        identifier), scope)
    else
      throwErrorAt identifier
        "unbound variable or undeclared constant '{name}'"
  | _ => throwErrorAt source "expected a name"

private def checkArity (signature : Signature) (source : Syntax) (count
    : Nat) : CoreM Unit :=
  F0.checkArity ⟨signature.name, signature.labels⟩ source count

private def elabFormula (context : Context) (scope : List Binding)
    (source : TSyntax `q1sFormula) : CoreM (Formula × List Binding) :=
      do
  match source with
  | `(q1sFormula| $relation:ident ($arguments:q1sTerm,*)) =>
    let signature ← lookupFactSignature context relation
    let arguments := arguments.getElems
    checkArity signature source arguments.size
    let mut terms := #[]
    let mut scope := scope
    for (argument, parameter) in arguments.toList.zip
      signature.parameters do
      let (term, updatedScope) ← elabTerm context scope parameter.sort
        argument
      terms := terms.push term
      scope := updatedScope
    return (.atom ⟨signature.name, terms.toList⟩, scope)
  | `(q1sFormula| ($body:q1sFormula)) =>
    elabFormula context scope body
  | `(q1sFormula| $left:q1sFormula ∧ $right:q1sFormula) =>
    let (left, scope) ← elabFormula context scope left
    let (right, scope) ← elabFormula context scope right
    return (.conj left right, scope)
  | `(q1sFormula| ∃ $binders:q1sBinder*, $body:q1sFormula) =>
    let bindings ← resolveBindings context (← binders.mapM elabBinder)
    let (body, scope) ← elabFormula context (bindings ++ scope) body
    let parameters ← (scope.take bindings.length).mapM
      Binding.toParameter
    return (parameters.foldr Formula.exists body, scope.drop
      bindings.length)
  | _ => throwErrorAt source "expected a conjunctive formula"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Elaborate a formula with no free variables. -/
def elabClosedFormula (context : Context) (source : TSyntax `q1sFormula)
    : CoreM Formula := do
  let (formula, _) ← elabFormula context [] source
  return formula

/--
Check a header and its optional body before making the relation visible.
-/
def elabRelation (context : Context) (source : TSyntax `q1sRelationDecl)
    : CoreM Context := do
  let `(q1sRelationDecl| def $relation:ident
    ($parameters:q1sParameter,*) $[:= $body:q1sFormula]?) := source
    | throwErrorAt source "expected a relation declaration"
  let name := identifierName relation
  if context.relations.contains name then
    throwErrorAt relation "relation '{name}' is already declared"
  let scope ← resolveBindings context (← parameters.getElems.mapM
    elabParameter)
  let (body, scope) ← match body with
    | none => pure (none, scope)
    | some source => do
      let (body, scope) ← elabFormula context scope source
      pure (some body, scope)
  let parameters ← scope.mapM Binding.toParameter
  let declaration : Relation :=
    { signature := ⟨name, parameters⟩, body }
  return { context with relations :=
    context.relations.insert name declaration }

/-- Check a ground fact before handing it to the shared fact store. -/
def elabFact (context : Context) (source : TSyntax `q1sFact) : CoreM
    F0.GroundAtom := do
  let `(q1sFact| $relation:ident ($arguments:ident,*)) := source
    | throwErrorAt source "expected a ground atom"
  let signature ← lookupFactSignature context relation
  let arguments := arguments.getElems
  checkArity signature source arguments.size
  let values ← (arguments.toList.zip signature.parameters).mapM fun
    (argument, parameter) =>
    elabConstantTerm context parameter.sort argument
  return ⟨signature.name, values⟩

end LogicDsl.Q1S
