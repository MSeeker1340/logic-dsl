import LogicDsl.Utilities.Answers
import LogicDsl.Logics.Relational.F0.Document
import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.Q1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
We can now find the people who satisfy the staffing formula. How can
we ask the same question again after recording another fact? In
Chapter 1, `#query` gave us a way to ask about a relation by name.
We can use that same request for the staffing question if we give its
formula a name and record which free variables to report.

An F0 signature already gives us a name and ordered position labels.
In a relation definition, each label also names a free variable in the
formula. We distinguish a definition from a signature alone by putting
`:=` and the formula after the header.

```
def StaffInNewZealand(person) := ∃ org, Works(person, org) ∧ Located(org, "nz");
```

Each request uses the facts visible at its position to determine which
values of `person` satisfy the body. An assertion still records one
fully supplied tuple. For a yes-or-no question, we can extend `#check`
to accept a closed formula. Both languages use the same block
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

Every relation needs the same signature checks, so the F0 declaration
elaborator can register all of them. The formula bodies need separate
storage keyed by the same names. If an atom keeps its Chapter 1 meaning,
it tests a recorded fact. We therefore put only signatures without a
formula body in scope for atoms and assertions.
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
  let context : FormulaContext :=
    { relations := baseRelations relations bodies, scope := signature.labels }
  let body ← elabFormula context source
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
within the formula. Either kind of relation supplies its output labels
through the signature. Its answers come from the formula when there is
a body, or from the recorded tuples when there is none. Both follow the
same formatting path because `formatAssignments` only needs the labels
and values.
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
      let context : FormulaContext := { relations := baseRelations relations bodies, scope := [] }
      let formula ← elabFormula context source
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
The program asks about the same defined relation twice. The two requests
see different facts because Bob's employment is asserted between them.
Which person gains a witness, and which earlier witness still works?
The intervening `#check` binds `person` as well, so it can answer yes
as soon as it finds one person who works at the lab.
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
