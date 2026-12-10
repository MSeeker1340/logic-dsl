import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.Q1S.AbstractSyntax
import LogicDsl.Logics.Relational.Q1S.Grammar
import LogicDsl.Utilities.Names
import LogicDsl.Utilities.Syntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
The grammar tells us where names and annotations occur. Elaboration
must establish that the names are declared, that arguments fit their
relation positions, and that each variable has a single sort in its
scope. The checker can infer a missing sort as it reads the formula:
each argument position supplies an expected sort, and a later use of
the same variable must agree with the sort already recorded for it.

As in F0, declaration elaboration extends the context one item at a
time. A constant's annotation must name an available sort. A relation
lookup for an atom also checks that the relation is one whose tuples
are recorded as facts.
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

/-!
A constant's declared sort is fixed. To check a constant argument,
look up that sort and compare it with the sort required by its
position. The result can still be the name used by F0.
-/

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

/-!
# Learning a variable's sort

A variable can be in scope while its sort is still unknown. During
elaboration we keep a `Binding` with an optional sort, initialized
from the annotation if there is one. Saving the binder's `Ident`
lets us point to it if we get to the end of its scope and still need
an annotation. A checked `Parameter` always has a sort.

The quotation patterns extract the name and optional sort annotation
as syntax. `resolveBindings` checks that each annotation names a
declared sort before using it to initialize the binding. A list of
binders introduces one binding per name so each use has a unique
meaning in that scope. The shared `distinctNames` helper, described in
the Utilities appendix, enforces this rule. A binder can still shadow
a name from an enclosing scope.
-/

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

/-!
When a variable occurs in an atom, its expected sort constrains its
binding. The first visible binding for the name controls that use.
If its sort is missing, record the expected sort. If it already has a
sort, check equality. This is sort inference by comparing and filling
in named sorts. It only needs the current scope and the expected sort
from the signature.
-/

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

/-!
# Passing bindings through a formula

An atom pairs its arguments with the signature positions. We first
reuse F0's arity check with the ordered labels, so the pairing accounts
for every argument. Each checked argument returns any newly learned
sorts for the next argument. A conjunction does the same from its
left formula to its right.

In `WorkLocations(person, org, country)`, the header puts three
variables in scope with their sorts unknown. `Works(person, org)`
records `Person` for `person`, then `Organization` for `org`.
`Located(org, country)` confirms the sort of `org` and supplies
`Country` for `country`. In the variant with
`Works(x, o) ∧ Located(o, x)`, the last position requires `Country`
after the first position has already given `x` the sort `Person`.
Elaboration can report the conflict at that second use.

An existential prepends its own bindings so lookup finds the local
name first. Checking the body can refine sorts in both the local
prefix and the outer suffix. We turn the prefix into parameters for
the existential tree and return the suffix as the updated outer scope.

In `StaffInNewZealand(person)`, the body `∃ org, Works(person, org) ∧
Located(org, nz)` constrains the local `org` and the enclosing
`person`. The formula keeps the resolved `org` parameter, and the
returned scope keeps `person` with the sort learned inside the body.

The recursive calls follow smaller syntax children. We use the same
syntax-size lemma from the Utilities appendix as in Q1 elaboration.
-/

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

/-!
# Finishing checks and declarations

A standalone formula check starts with an empty scope. For a relation
definition, the header supplies the starting scope. After checking the
body, the header bindings must all convert to parameters. A fact
relation has no body to refine its bindings, so every sort comes from
its header. Once the signature and any body are checked, both become
available under the relation's name. In the quotation for a
declaration, `$[:= $body:q1sFormula]?` captures the body only when
the `:=` clause is present.
-/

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

/-!
A ground fact also checks its arity and positional sorts, here using
only declared constants. After that check the ground atom needs just
the relation name and the values in order. The context retains the
sorts we will need when choosing values for formula variables.
-/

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
