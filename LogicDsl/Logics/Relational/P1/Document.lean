import LogicDsl.Logics.Relational.P1.Elaboration
import LogicDsl.Logics.Relational.P1.Search
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A request uses the clauses above it, in source order. It reports one
assignment per successful branch, including repeated assignments from
different proofs. An unbound variable is printed as a generated name
such as `_v0`. Repeated uses of that name in one answer share a variable.

Use `dsl { … }` when importing P1 alone. When earlier fragments are also
imported, choose `dsl p1 { … }` to select P1 for documents their grammars
also accept.
-/

namespace LogicDsl.P1

open Lean Elab Command

declare_syntax_cat p1Item
syntax p1Declaration : p1Item
syntax p1Clause : p1Item
syntax "#query" ident (" for " num)? : p1Item

syntax (priority := 700) "dsl" "{" (p1Item ";")* "}" : command
syntax "dsl" &"p1" "{" (p1Item ";")* "}" : command

private def renderTerm (variables : List Variable) (term : Term Variable) : String :=
  match term with
  | .variable id => s!"_v{variables.idxOf id}"
  | .literal value => reprStr value
  | .constructor name arguments =>
    let rendered := arguments.map (renderTerm variables)
    name ++ "(" ++ String.intercalate ", " rendered ++ ")"

private def renderAnswer (labels : List String) (answer : Answer) : String :=
  let variables := (answer.values.flatMap Term.variables).eraseDups
  let fields := (labels.zip answer.values).map fun (label, value) =>
    label ++ ": " ++ renderTerm variables value
  "{" ++ String.intercalate ", " fields ++ "}"

private def renderResult (labels : List String) (result : SearchResult) : String :=
  let answers := "[" ++ String.intercalate ", " (result.answers.map (renderAnswer labels)) ++ "]"
  if result.limitReached then
    answers ++ "\nSearch incomplete (state budget reached)."
  else
    answers

private def elabDocument (items : Array (TSyntax `p1Item)) : CoreM Unit := do
  let mut context : Context := {}
  let mut clauses : Array Clause := #[]
  for item in items do
    match item with
    | `(p1Item| $source:p1Declaration) =>
      context ← elabDeclaration context source
    | `(p1Item| $source:p1Clause) =>
      clauses := clauses.push (← elabClause context source)
    | `(p1Item| #query $name:ident $[for $limit:num]?) =>
      let signature ← lookupPredicate context name
      let budget := (limit.map (·.getNat)).getD defaultBudget
      let result := query clauses.toList signature.name signature.labels budget
      logInfoAt item (renderResult signature.labels result)
    | _ => throwErrorAt item "unrecognized P1 item"

elab_rules : command
  | `(dsl { $[$items:p1Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl p1 { $[$items:p1Item;]* }) => liftCoreM (elabDocument items)

/-!
`for n` limits the number of visited search states, including a successful
state with no goals left. The default is 1000. If there are still branches
to visit, the output marks the search incomplete. Answers already found
remain valid.
-/

dsl {
  def Member(element, list) : Predicate;
  def cons(head, tail) : Constructor;
  def nil() : Constructor;
  ∀ x t, Member(x, cons(x, t));
  ∀ x y t, Member(x, t) → Member(x, cons(y, t));
  def Listed(element) : Predicate;
  ∀ x, Member(x, cons("alice", cons("bob", nil()))) → Listed(x);
  #query Listed for 3;
  -- [{element: "alice"}]
  -- Search incomplete (state budget reached).
  #query Listed; -- [{element: "alice"}, {element: "bob"}]
}

end LogicDsl.P1
