import LogicDsl.Utilities.Answers
import LogicDsl.Logics.Relational.F0.Document
import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.Q1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A view definition gives a condition that later requests can ask about.
To let each request see the facts asserted so far, store the header
and formula at the definition and compute the rows when the request
runs. Thus two occurrences of `#query StaffInNewZealand` can report
different rows even though they refer to the same definition.

In Chapter 1, `#query` takes a relation name. A view also has a name
and a header, so the request can keep the same spelling. In the
declaration, put the view's formula after `:=`. This lets
the parser read the header with the same rule as a base relation's
signature and then tell from the following token which item it has.

An assertion still records one fully supplied tuple. A check reads a
formula and asks whether it holds. Both languages use the same block
spelling. When Q1 is available, its higher-priority command handles
blocks that both grammars recognize.
-/

namespace LogicDsl.Q1

open Lean Elab Command
open LogicDsl.Utilities (distinctNames formatAssignments identifierName)
open LogicDsl.F0 (FactSet)

declare_syntax_cat q1Item
syntax f0Decl : q1Item
syntax f0Decl " := " q1Formula : q1Item
syntax f0Atom : q1Item
syntax "#check" q1Formula : q1Item
syntax "#query" ident : q1Item
syntax (priority := high) "dsl" "{" (q1Item ";")* "}" : command

/-!
A view header introduces the names that its body may use free. Each
header name must identify a distinct output position and have a free
occurrence in the body. For example, a body that immediately rebinds
`person` and uses it only under that binder supplies no condition on
the reported `person`. We can detect that after elaborating the
formula by inspecting its free occurrences.

As in F0, `identifierName` reads the written name from the header.
`distinctNames` preserves output order and reports a repeated name at
its second occurrence. You can skip both utility definitions and use
the resulting names to follow the scope check.

The relations and views share the names that `#query` can look up.
Keep the views in their own map so formula atoms resolve just the base
relations. A declaration elaborates its body with the relations known
at that point. The view stores the formula and the header, so a
later request can evaluate it with newly recorded facts.
-/

private def elabView (relations : F0.Context) (views : Std.HashMap String View)
    (header : TSyntax `f0Decl) (source : TSyntax `q1Formula) :
    CoreM (Std.HashMap String View) := do
  let `(f0Decl| def $viewName:ident ($outputs:ident,*)) := header
    | throwErrorAt header "expected a view header"
  let name := identifierName viewName
  if views.contains name || relations.contains name then
    throwErrorAt viewName "'{name}' is already declared"
  let outputNames ← distinctNames outputs.getElems fun output =>
    m!"duplicate output variable '{output}' in view '{name}'"
  let body ← elabFormula relations outputNames source
  let free := body.freeVariables
  for output in outputs.getElems do
    unless free.contains (identifierName output) do
      throwErrorAt output "output variable '{identifierName output}' has no free occurrence in the view body"
  return views.insert name ⟨outputNames, body⟩

/-!
With a place to store each definition, we can now run the items in
document order. Each block starts with an empty vocabulary and fact
set. Each assertion extends the facts visible to subsequent requests. A check starts with
no variable names in scope, so any variable it uses must have a binder
within the formula. A named query takes either the view's answers or
the base relation's tuples. Both provide labels and values to
`formatAssignments`, which labels each row and sorts the rows for display.
You can skip its definition and focus on how the request gets those rows.
-/

private def elabDocument (items : Array (TSyntax `q1Item)) : CoreM Unit := do
  let mut relations : F0.Context := {}
  let mut views : Std.HashMap String View := {}
  let mut facts : FactSet := {}
  for item in items do
    match item with
    | `(q1Item| $header:f0Decl := $body:q1Formula) =>
      views ← elabView relations views header body
    | `(q1Item| $declaration:f0Decl) =>
      let `(f0Decl| def $relation:ident ($_:ident,*)) := declaration
        | throwErrorAt declaration "expected a relation declaration"
      let name := identifierName relation
      if views.contains name then
        throwErrorAt relation "'{name}' is already declared"
      relations ← F0.elabDeclaration relations declaration
    | `(q1Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom relations source)
    | `(q1Item| #check $source:q1Formula) =>
      let formula ← elabFormula relations [] source
      logInfoAt item (toString (formula.holds facts))
    | `(q1Item| #query $target:ident) =>
      let name := identifierName target
      let (labels, rows) ←
        if let some view := views[name]? then
          pure (view.outputs, view.answers facts)
        else if let some signature := relations[name]? then
          pure (signature.labels, facts.tuples name)
        else
          throwErrorAt target "unknown relation or view '{name}'"
      logInfoAt item (formatAssignments labels rows)
    | _ => throwErrorAt item "unrecognized Q1 item"

elab_rules : command
  | `(dsl { $[$items:q1Item;]* }) => liftCoreM (elabDocument items)

/-!
Read down the program and predict each request. At the first query,
`"lab"` is a witness for Alice. Ben's only workplace is the clinic,
whose location is unrecorded. The closed check has no output
variables. It asks whether some person works at the lab, and Alice
witnesses it. Once Bob's employment is recorded, the same view includes
him because the lab also witnesses his two conditions.
-/

dsl {
  def Works(person, org);
  def Located(org, country);
  Works("alice", "lab");
  Works("ben", "clinic");
  Located("lab", "nz");
  def StaffInNewZealand(person) :=
    ∃ org, Works(person, org) ∧ Located(org, "nz");
  #query StaffInNewZealand; -- [{person: "alice"}]
  #check ∃ person, Works(person, "lab"); -- true
  Works("bob", "lab");
  #query StaffInNewZealand; -- [{person: "alice"}, {person: "bob"}]
}

/-!
The two queries evaluated one formula against different facts. We can
also hold the facts fixed and compare two formulas. In the grammar,
moving a parenthesis changed the scope of `org`. Under what condition
can we move an existential across a conjunction and get the same truth
value for every assignment?
-/

end LogicDsl.Q1
