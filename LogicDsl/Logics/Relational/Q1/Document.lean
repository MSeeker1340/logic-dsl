import LogicDsl.Utilities.Answers
import LogicDsl.Logics.Relational.F0.Document
import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.Q1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A relation definition puts a formula after its signature. The
signature supplies the name and the order of its parameters. The
formula says which values satisfy the definition. A request evaluates
the formula against the facts visible at that point, so two requests
for `StaffInNewZealand` can give different answers as facts are added.

The definition reuses the signature syntax from Chapter 1. A formula
after `:=` gives the relation a body. The request still uses
`#query` followed by the relation name.

An assertion still records one fully supplied tuple. A check reads a
formula and asks whether it holds. Both languages use the same block
spelling. When Q1 is available, its higher-priority command handles
blocks that both grammars recognize.
-/

namespace LogicDsl.Q1

open Lean Elab Command
open LogicDsl.Utilities (formatAssignments identifierName)
open LogicDsl.F0 (FactSet)

declare_syntax_cat q1Item
syntax f0Decl : q1Item
syntax f0Decl " := " q1Formula : q1Item
syntax f0Atom : q1Item
syntax "#check" q1Formula : q1Item
syntax "#query" ident : q1Item
syntax (priority := high) "dsl" "{" (q1Item ";")* "}" : command

/-!
A definition's header introduces the names that its body may use free. Each
header name must identify a distinct output position and have a free
occurrence in the body. For example, a body that immediately rebinds
`person` and uses it only under that binder supplies no condition on
the reported `person`. We can detect that after elaborating the
formula by inspecting its free occurrences.

Reuse the F0 declaration elaborator to register every signature.
Store a formula body under the same name when the declaration has
one. In Q1 only relations declared without a body can occur in
atoms. The absence of a body tells us which signatures to supply
when elaborating atoms and formulas.
-/

private def baseRelations (relations : F0.Context) (bodies : Std.HashMap String Formula) :
    F0.Context :=
  relations.filter fun name _ => !bodies.contains name

private def elabDefinition (relations : F0.Context) (bodies : Std.HashMap String Formula)
    (header : TSyntax `f0Decl) (source : TSyntax `q1Formula) :
    CoreM (F0.Context × Std.HashMap String Formula) := do
  let `(f0Decl| def $relation:ident ($outputs:ident,*)) := header
    | throwErrorAt header "expected a relation signature"
  let extended ← F0.elabDeclaration relations header
  let signature ← F0.lookupRelation extended relation
  let body ← elabFormula (baseRelations relations bodies) signature.labels source
  let free := body.freeVariables
  for output in outputs.getElems do
    unless free.contains (identifierName output) do
      throwErrorAt output "output variable '{identifierName output}' has no free occurrence in the relation body"
  return (extended, bodies.insert signature.name body)

/-!
With a place to store each definition, we can now run the items in
document order. Each block starts with an empty vocabulary and fact
set. Each assertion extends the facts visible to subsequent requests. A check starts with
no variable names in scope, so any variable it uses must have a binder
within the formula. A named query reads the signature first. If the
relation has a body, evaluate the formula. Otherwise, use its recorded
tuples. Pass the signature labels and answers to `formatAssignments`,
which pairs labels with values and sorts the results for display.
-/

private def elabDocument (items : Array (TSyntax `q1Item)) : CoreM Unit := do
  let mut relations : F0.Context := {}
  let mut bodies : Std.HashMap String Formula := {}
  let mut facts : FactSet := {}
  for item in items do
    match item with
    | `(q1Item| $header:f0Decl := $body:q1Formula) =>
      let (extended, definitions) ← elabDefinition relations bodies header body
      relations := extended
      bodies := definitions
    | `(q1Item| $declaration:f0Decl) =>
      relations ← F0.elabDeclaration relations declaration
    | `(q1Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom (baseRelations relations bodies) source)
    | `(q1Item| #check $source:q1Formula) =>
      let formula ← elabFormula (baseRelations relations bodies) [] source
      logInfoAt item (toString (formula.holds facts))
    | `(q1Item| #query $target:ident) =>
      let signature ← F0.lookupRelation relations target
      let answers := match bodies[signature.name]? with
        | some body => body.answers signature.labels facts
        | none => facts.tuples signature.name
      logInfoAt item (formatAssignments signature.labels answers)
    | _ => throwErrorAt item "unrecognized Q1 item"

elab_rules : command
  | `(dsl { $[$items:q1Item;]* }) => liftCoreM (elabDocument items)

/-!
The program below queries the same defined relation twice. To predict the second
answer from the first, inspect the one fact inserted between the
requests. Which person gains a witness, and which earlier witness
still works? At the intervening `#check`, all variables are bound.
A single witness there suffices for a Boolean answer.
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
