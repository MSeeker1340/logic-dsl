import LogicDsl.Logics.Relational.Q1.Evaluation
import LogicDsl.Logics.Relational.Q1S.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A sorted formula needs a rule for which objects a variable can take.
Q1 already limits its search to the active domain, the distinct names
in the visible facts. Q1S uses that same evidence for which names are
available and uses the declarations to decide which variables may
take them. The active domain of a sort consists of the names of that
sort occurring in any argument position of a visible fact.

With `Works(alice, lab)` and `Located(lab, nz)`, there is one
candidate for each of `Person`, `Organization`, and `Country`.
Although `lab` appears twice, Q1's `activeDomain` already gives each
name once. We group those names using the sort of each constant in the
context. Checking facts in a document has already ensured those
names have declarations.
-/

namespace LogicDsl.Q1S

open LogicDsl.F0 (FactSet)
open LogicDsl.Q1 (Assignment)

abbrev ActiveDomains := Std.HashMap SortName (List String)

/--
Collect the names appearing in facts, grouped by their declared sorts.
-/
def activeDomains (context : Context) (facts : FactSet) : ActiveDomains
    := Id.run do
  let mut domains : ActiveDomains := {}
  for name in Q1.activeDomain facts do
    if let some sort := context.constants[name]? then
      let values := domains[sort]?.getD []
      domains := domains.insert sort (name :: values)
  return domains

/-!
# Choosing witnesses

Q1's assignment still maps a variable name to an object name.
An atom only reads the term values and checks the resulting ground
fact, so we can call Q1's atom evaluator with an empty domain argument.
A conjunction tests both parts with the same assignment. An
existential looks up the list for its binder's sort and tries that
list, extending the assignment with each candidate in turn. A sort
that has no names in the facts supplies the empty list. The
existential then returns false even if its body never uses the
bound variable.

For `∃ org, Works(alice, org) ∧ Located(org, nz)`, we try the lab
from the organization list. That assignment makes both ground atoms
hold. A closed check computes the sort domains from the current facts
once and starts with an empty assignment.
-/

/-- Evaluate using the given sort domains and variable assignment. -/
def Formula.eval (facts : FactSet) (domains : ActiveDomains) : Formula →
    Assignment → Bool
  | .atom application, assignment =>
    (Q1.Formula.atom application).eval facts [] assignment
  | .conj left right, assignment =>
    left.eval facts domains assignment && right.eval facts domains
      assignment
  | .exists parameter body, assignment =>
    let values := domains[parameter.sort]?.getD []
    values.any fun value => body.eval facts domains (assignment.insert
      parameter.label value)

/-- Test a closed formula against the current facts. -/
def Formula.holds (formula : Formula) (context : Context) (facts :
    FactSet) : Bool :=
  formula.eval facts (activeDomains context facts) Assignment.empty

/-!
# Choosing output values

A formula definition gives a sort for each output position. We use
the same recursion as in Q1, choosing each position's value from its
own list. After the last parameter, a true body contributes one empty
suffix (`[[]]`). Each earlier call prepends the value it chose.
A false body contributes zero tuples. If an output sort has no
candidates, there is no complete tuple to check.

For `WorkLocations`, the three lists in the example supply the
candidate tuple with Alice, the lab, and New Zealand in that order.
Testing the body keeps it. A query for a fact relation can still read
the recorded tuples directly. A query for a definition supplies the
signature parameters and the current sorted domains to the evaluator.
-/

/--
Enumerate tuples satisfying the formula in output parameter order.
-/
def Formula.answers (body : Formula) (outputs : List Parameter) (facts :
    FactSet)
    (domains : ActiveDomains) : List (List String) :=
  let rec collect (parameters : List Parameter) (assignment :
    Assignment) : List (List String) :=
    match parameters with
    | [] => if body.eval facts domains assignment then [[]] else []
    | parameter :: rest =>
      let values := domains[parameter.sort]?.getD []
      values.flatMap fun value =>
        (collect rest (assignment.insert parameter.label value)).map
          (value :: ·)
  collect outputs Assignment.empty

/-- Retrieve recorded or derived tuples for a named relation. -/
def Relation.answers (relation : Relation) (context : Context) (facts :
    FactSet) :
    List (List String) :=
  match relation.body with
  | none => facts.tuples relation.signature.name
  | some body => body.answers relation.signature.parameters facts
    (activeDomains context facts)

end LogicDsl.Q1S
