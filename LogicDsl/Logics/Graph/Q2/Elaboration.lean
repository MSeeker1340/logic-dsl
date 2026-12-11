import LogicDsl.Logics.Graph.G1.Elaboration
import LogicDsl.Logics.Graph.Q2.AbstractSyntax
import LogicDsl.Logics.Graph.Q2.Grammar

set_option doc.verso true

/-!
A pattern variable gets its scope from the definition header. In a
graph assertion a bare identifier refers to a blank handle. Inside
a pattern it refers to a variable. Its occurrences within a single
match agree, while different matches can bind it to different values.
The context keeps previously defined queries alongside the G1 input.
We reuse G1's check for the triple relation and the names utility's
check for distinct parameters.
-/
namespace LogicDsl.Q2

open Lean
open LogicDsl.Utilities (distinctNames identifierName)

structure Context where
  input : G1.Context := {}
  queries : Std.HashMap String Query := {}

private def elabTerm (scope : List String) (source : TSyntax `g1Node) :
    CoreM Term := do
  match source with
  | `(g1Node| $name:str) => return .named name.getString
  | `(g1Node| $binder:ident) =>
    let name := identifierName binder
    unless scope.contains name do
      throwErrorAt binder "unbound pattern variable '{name}'"
    return .variable name
  | _ => throwErrorAt source "expected a pattern term"

private def elabPattern (context : G1.Context) (scope : List String)
    (source : TSyntax `q2Triple) : CoreM Pattern := do
  match source with
  | `(q2Triple| $relation:ident($subject:g1Node, $property:g1Node,
    $object:g1Node)) =>
    let _ ← context.lookupRelation relation
    return ⟨← elabTerm scope subject, ← elabTerm scope property, ←
      elabTerm scope object⟩
  | _ => throwErrorAt source "expected a triple pattern"

def Context.lookupQuery (context : Context) (source : Ident) : CoreM
    Query := do
  let name := identifierName source
  if let some query := context.queries[name]? then return query
  throwErrorAt source "unknown graph query '{name}'"

def Context.checkNewName (context : Context) (source : Ident) : CoreM
    String := do
  let name := identifierName source
  if context.queries.contains name || context.input.hasName name then
    throwErrorAt source "name '{name}' is already declared"
  return name

/-!
A definition needs a name distinct from earlier queries and G1
declarations. A pattern definition also checks that every parameter
occurs in a pattern. Together with the check on each variable
occurrence, this means that a successful full match binds every header
variable. In a projection definition the list after {lit}`π` must agree
with the new header in order. Each column must be visible in the source
query. The new query keeps the source patterns and replaces the output
labels.
-/
def elabDefinition (context : Context) (source : TSyntax `q2Definition)
    : CoreM Context := do
  match source with
  | `(q2Definition| def $name:ident($parameters:ident,*) :=
    $first:q2Triple $[∧ $rest:q2Triple]*) =>
    let name ← context.checkNewName name
    let labels ← distinctNames parameters.getElems (fun label =>
      m!"duplicate parameter '{label}'")
    let patterns ← (first :: rest.toList).mapM (elabPattern
      context.input labels)
    let variables := patterns.flatMap Pattern.variables
    for parameter in parameters.getElems do
      unless variables.contains (identifierName parameter) do
        throwErrorAt parameter
          (m!"parameter '{identifierName parameter}' " ++
           m!"does not occur in the pattern")
    return { context with queries :=
      context.queries.insert name ⟨patterns, labels⟩ }
  | `(q2Definition|
      def $name:ident($parameters:ident,*) :=
        π($columns:ident,*) $target:ident) =>
    let name ← context.checkNewName name
    let labels ← distinctNames parameters.getElems (fun label =>
      m!"duplicate parameter '{label}'")
    let query ← context.lookupQuery target
    unless columns.getElems.toList.map identifierName == labels do
      throwErrorAt source
        "projection columns must match the definition header in order"
    for column in columns.getElems do
      unless query.labels.contains (identifierName column) do
        throwErrorAt column
          "unknown source column '{identifierName column}'"
    return { context with queries :=
      context.queries.insert name { query with labels } }
  | _ => throwErrorAt source "expected a graph query definition"

/-!
We can now find assignments to the full set of pattern variables,
then read just the requested values from each one.
-/
end LogicDsl.Q2
