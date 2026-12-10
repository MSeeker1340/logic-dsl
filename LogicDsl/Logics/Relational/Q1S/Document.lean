import LogicDsl.Logics.Relational.Q1S.Elaboration
import LogicDsl.Logics.Relational.Q1S.Evaluation
import LogicDsl.Utilities.Answers

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A document gives a meaning to a request at a particular point in a
sequence of declarations and facts. As in Q1, a block starts with an
empty context and fact set. The context now also records sorts and the
sort of each constant. The fact set grows when a checked fact is
inserted. Each request uses the context and facts visible at its
position.

A `#check` elaborates a closed formula and reports its truth value.
For a `#query`, the relation supplies the tuples and signature labels.
The shared `formatAssignments` helper, described in the Utilities
appendix, pairs those labels with the values as in Q1.
-/

namespace LogicDsl.Q1S

open Lean Elab Command
open LogicDsl.Utilities (formatAssignments)

private def elabDocument (items : Array (TSyntax `q1sItem)) : CoreM Unit
    := do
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
      logInfoAt item (formatAssignments relation.signature.labels
        answers)
    | _ => throwErrorAt item "unrecognized Q1S item"

elab_rules : command
  | `(dsl { $[$items:q1sItem;]* }) => liftCoreM (elabDocument items)

/-!
# Following the shared organization

The first program records Alice's employment and the lab's location.
Use the two facts to predict the first three requests. Which
organization can appear in the `WorkLocations` tuple? Which fields
will the staffing query report when `org` is local to its formula?
For the closed check, look for a person who works at the lab.

When does Bob become available to the staffing query? He is declared
at the start. Compare the staffing requests before and after the
document records his employment.
-/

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
  def WorkLocations(person, org, country) := Works(person, org) ∧
      Located(org, country);
  def StaffInNewZealand(person) := ∃ org, Works(person, org) ∧
      Located(org, nz);
  #query WorkLocations;
  #query StaffInNewZealand;
  #check ∃ person, Works(person, lab);
  Works(bob, lab);
  #query StaffInNewZealand;
}

/-!
The first tuple shows Alice, the lab, and New Zealand. The lab
witnesses `org` in the staffing formula for Alice. The staffing header
only requests `person`. Alice witnesses `person` in the closed check.
Inserting Bob’s fact puts him in the `Person` active domain and makes
the staffing body hold for him at the last request.

The following document illustrates a sort error. It would be rejected
at the second occurrence of `x`. `Works` requires `Person` and
`Located` requires `Country` at the positions where `x` appears.

```
dsl {
  def Person : Sort;
  def Organization : Sort;
  def Country : Sort;
  def Works(person: Person, org: Organization);
  def Located(org: Organization, country: Country);
  def BadJoin(x, o) := Works(x, o) ∧ Located(o, x);
}
```
-/

/-!
# When a sort has no candidates

An annotation supplies a sort even if the body never uses the
variable. It determines where evaluation looks for candidate values.
The next document declares `nz` as a country, but the only fact is
`Present(alice)`. Which names enter each active domain? The
definitions `Countries` and `People` use the same body, and the
existential tests that body as well. Predict how the Country domain
affects the first query and the existential check. Then compare the
`People` query, whose output parameter has sort `Person`.
-/

dsl {
  def Person : Sort;
  def Country : Sort;
  def alice : Person;
  def nz : Country;
  def Present(person: Person);
  Present(alice);
  def Countries(country: Country) := Present(alice);
  #query Countries;
  #check ∃ (country : Country), Present(alice);
  def People(person: Person) := Present(alice);
  #query People;
}

/-!
The active domain for `Country` is empty. `Countries` has no output
tuples to try, and the existential has no witness. For `People`,
the fact `Present(alice)` gives us Alice as a candidate and also
makes the body hold. The declarations tell us which sorts names
belong to. The facts tell us which names we can assign in a query.

Q1S uses the sorts to check facts and formulas and to choose values
from the recorded facts. The next chapter follows a second branch
from Q1. It asks how rules can derive additional facts for queries
to use.
-/

end Examples

end LogicDsl.Q1S
