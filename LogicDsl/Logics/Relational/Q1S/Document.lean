import LogicDsl.Logics.Relational.Q1S.Elaboration
import LogicDsl.Logics.Relational.Q1S.Evaluation
import LogicDsl.Utilities.Answers

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A `dsl` block starts with an empty vocabulary and fact set. Declarations
and facts enter the context in document order. Each request sees the facts
recorded at its position.
-/

namespace LogicDsl.Q1S

open Lean Elab Command
open LogicDsl.Utilities (formatAssignments)

private def elabDocument (items : Array (TSyntax `q1sItem)) : CoreM Unit := do
  let mut vocabulary : Vocabulary := {}
  let mut facts : F0.FactSet := {}
  for item in items do
    match item with
    | `(q1sItem| def $sort:ident : Sort) =>
      vocabulary ← declareSort vocabulary sort
    | `(q1sItem| def $name:str : $sort:ident) =>
      vocabulary ← declareConstant vocabulary name sort
    | `(q1sItem| $declaration:q1sRelationDecl) =>
      vocabulary ← elabRelation vocabulary declaration
    | `(q1sItem| $source:f0Atom) =>
      facts := facts.insert (← elabFact vocabulary source)
    | `(q1sItem| #check $source:q1sFormula) =>
      let formula ← elabClosedFormula vocabulary source
      logInfoAt item (toString (formula.holds vocabulary facts))
    | `(q1sItem| #query $name:ident) =>
      let relation ← lookupRelation vocabulary name
      let answers := relation.answers vocabulary facts
      logInfoAt item (formatAssignments relation.signature.labels answers)
    | _ => throwErrorAt item "unrecognized Q1S item"

elab_rules : command
  | `(dsl { $[$items:q1sItem;]* }) => liftCoreM (elabDocument items)

namespace Examples

/--
info: [{person: "alice", org: "lab", country: "nz"}]
---
info: [{person: "alice"}]
---
info: true
---
info: [{person: "alice"}, {person: "bob"}]
-/
#guard_msgs in
dsl {
  def Person : Sort;
  def Organization : Sort;
  def Country : Sort;
  def "alice" : Person;
  def "bob" : Person;
  def "lab" : Organization;
  def "nz" : Country;
  def Works(person: Person, org: Organization);
  def Located(org: Organization, country: Country);
  Works("alice", "lab");
  Located("lab", "nz");
  def WorkLocations(person, org, country) := Works(person, org) ∧ Located(org, country);
  def StaffInNewZealand(person) := ∃ org, Works(person, org) ∧ Located(org, "nz");
  #query WorkLocations;
  #query StaffInNewZealand;
  #check ∃ person, Works(person, "lab");
  Works("bob", "lab");
  #query StaffInNewZealand;
}

/-- error: variable 'x' has sort 'Person', but this position requires 'Country' -/
#guard_msgs in
dsl {
  def Person : Sort;
  def Organization : Sort;
  def Country : Sort;
  def Works(person: Person, org: Organization);
  def Located(org: Organization, country: Country);
  def BadJoin(x, o) := Works(x, o) ∧ Located(o, x);
}

/--
info: []
---
info: false
---
info: [{person: "alice"}]
-/
#guard_msgs in
dsl {
  def Person : Sort;
  def Country : Sort;
  def "alice" : Person;
  def "nz" : Country;
  def Present(person: Person);
  Present("alice");
  def Countries(country: Country) := Present("alice");
  #query Countries;
  #check ∃ (country : Country), Present("alice");
  def People(person: Person) := Present("alice");
  #query People;
}

end Examples

end LogicDsl.Q1S
