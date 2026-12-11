import LogicDsl.Logics.Relational.P1.Elaboration
import LogicDsl.Logics.Relational.P1.Search
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A named query asks for a proof of a predicate with one unknown per
declared position. For `Listed`, the label `element` gives the query
variable its name. The head of clause 3 connects that unknown to the
rule’s own `x`. Which values for it can we prove belong to the list
containing Alice and Bob?

A request uses the clauses above it in source order. Writing
`#query Listed for 3` gives this search three state visits. Leaving off
`for 3` gives it the default budget. When a document also fits an
earlier fragment’s grammar, `dsl p1 { … }` selects P1 explicitly.
-/

namespace LogicDsl.P1

open Lean Elab Command

declare_syntax_cat p1Item
syntax p1Declaration : p1Item
syntax p1Clause : p1Item
syntax "#query" ident (" for " num)? : p1Item

syntax (priority := 700) "dsl" "{" (p1Item ";")* "}" : command
syntax "dsl" &"p1" "{" (p1Item ";")* "}" : command

/-!
An answer can contain variables. Suppose we queried `Member` itself. The
first membership fact proves that an arbitrary head belongs to any list
with that head. The corresponding answer reads
`{element: _v0, list: cons(_v0, _v1)}`. Both appearances of `_v0` stand
for the same unknown, while the tail can vary independently.

To display that sharing, collect the distinct surviving variables across
all fields of one answer and number them in order. Use the predicate’s
labels for the fields. We display one assignment per successful branch
in discovery order. Two different proofs can therefore print the same
assignment.
-/

private def renderTerm (variables : List Variable) (term : Term
    Variable) : String :=
  match term with
  | .variable id => s!"_v{variables.idxOf id}"
  | .literal value => reprStr value
  | .constructor name arguments =>
    let rendered := arguments.map (renderTerm variables)
    name ++ "(" ++ String.intercalate ", " rendered ++ ")"

private def renderAnswer (labels : List String) (answer : Answer) :
    String :=
  let variables := (answer.values.flatMap Term.variables).eraseDups
  let fields := (labels.zip answer.values).map fun (label, value) =>
    label ++ ": " ++ renderTerm variables value
  "{" ++ String.intercalate ", " fields ++ "}"

private def renderResult (labels : List String) (result : SearchResult)
    : String :=
  let answers := "[" ++ String.intercalate ", " (result.answers.map
    (renderAnswer labels)) ++ "]"
  if result.limitReached then
    answers ++ "\nSearch incomplete (state budget reached)."
  else
    answers

/-!
Reading down the document, declarations extend the vocabulary and
clauses extend the program available for the next request. At a request,
the declared labels determine which variables to read from each proof. A
budget supplied with `for` replaces the default for this request.
-/

private def elabDocument (items : Array (TSyntax `p1Item)) : CoreM Unit
    := do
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
      let result := query clauses.toList signature.name signature.labels
        budget
      logInfoAt item (renderResult signature.labels result)
    | _ => throwErrorAt item "unrecognized P1 item"

elab_rules : command
  | `(dsl { $[$items:p1Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl p1 { $[$items:p1Item;]* }) => liftCoreM (elabDocument items)

/-!
# Which answers fit in three visits?

The first visit starts with `Listed(element)`. Clause 3 gives the
membership goal. The second visit tries the two membership clauses and
puts the head match first. The third visit sees its empty goal list and
records Alice. What can the request tell us about Bob? The branch for
clause 2 is still waiting, so the search is incomplete.

The second request uses the default budget of 1000. Predict the next
answer by following clause 2 to the tail. At the one-element list,
clause 1 finds Bob and clause 2 leaves a goal about `nil()`. The last
visit tries both membership heads against that empty list. Neither fits.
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
  #query Listed;
}

/-!
The first request reports Alice and a status line. Alice’s proof is
complete, and further branches await a visit.
The second request reports Alice and Bob. It ends without that line
because it exhausted all the branches, including the unsuccessful one at
the empty list.
-/

end LogicDsl.P1
