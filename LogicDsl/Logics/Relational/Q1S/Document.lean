import LogicDsl.Logics.Relational.Q1S.Elaboration
import LogicDsl.Logics.Relational.Q1S.Evaluation
import LogicDsl.Utilities.Answers

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A `dsl` block starts with an empty context and fact set. Declarations
and facts enter the context in document order. Each request sees the facts
recorded at its position.
-/

namespace LogicDsl.Q1S

open Lean Elab Command
open LogicDsl.Utilities (formatAssignments)

private def elabDocument (items : Array (TSyntax `q1sItem)) : CoreM Unit := do
  let mut context : Context := {}
  let mut facts : F0.FactSet := {}
  for item in items do
    match item with
    | `(q1sItem| def $sort:ident : Sort) =>
      context ← elabSortDeclaration context sort
    | `(q1sItem| def $name:ident : $sort:ident) =>
      context ← elabConstantDeclaration context name sort
    | `(q1sItem| $declaration:q1sRelationDecl) =>
      context ← elabRelation context declaration
    | `(q1sItem| $source:q1sFact) =>
      facts := facts.insert (← elabFact context source)
    | `(q1sItem| #check $source:q1sFormula) =>
      let formula ← elabClosedFormula context source
      logInfoAt item (toString (formula.holds context facts))
    | `(q1sItem| #query $name:ident) =>
      let relation ← lookupRelation context name
      let answers := relation.answers context facts
      logInfoAt item (formatAssignments relation.signature.labels answers)
    | _ => throwErrorAt item "unrecognized Q1S item"

elab_rules : command
  | `(dsl { $[$items:q1sItem;]* }) => liftCoreM (elabDocument items)

namespace Examples

dsl {
  def Person : Sort;
  def Organization : Sort;
  def Country : Sort;
  def alice : Person;
  def bob : Person;
  def lab : Organization;
  def nz : Country;
  def Works(person: Person, org: Organization);
  def Located(org: Organization, country: Country);
  Works(alice, lab);
  Located(lab, nz);
  def WorkLocations(person, org, country) := Works(person, org) ∧ Located(org, country);
  def StaffInNewZealand(person) := ∃ org, Works(person, org) ∧ Located(org, nz);
  #query WorkLocations; -- [{person: "alice", org: "lab", country: "nz"}]
  #query StaffInNewZealand; -- [{person: "alice"}]
  #check ∃ person, Works(person, lab); -- true
  Works(bob, lab);
  #query StaffInNewZealand; -- [{person: "alice"}, {person: "bob"}]
}

-- temporary: Uncomment the block to see the second `x` rejected because
-- it would need both `Person` and `Country` sorts.
/-
dsl {
  def Person : Sort;
  def Organization : Sort;
  def Country : Sort;
  def Works(person: Person, org: Organization);
  def Located(org: Organization, country: Country);
  def BadJoin(x, o) := Works(x, o) ∧ Located(o, x);
}
-/

dsl {
  def Person : Sort;
  def Country : Sort;
  def alice : Person;
  def nz : Country;
  def Present(person: Person);
  Present(alice);
  def Countries(country: Country) := Present(alice);
  #query Countries; -- []
  #check ∃ (country : Country), Present(alice); -- false
  def People(person: Person) := Present(alice);
  #query People; -- [{person: "alice"}]
}

end Examples

end LogicDsl.Q1S
