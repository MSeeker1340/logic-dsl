import LogicDsl.Logics.Relational.Q1.Evaluation
import LogicDsl.Logics.Relational.Q1S.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Q1S partitions Q1's active domain by sort. An existential tries the
recorded names of its binder's sort. Each output position ranges over
the recorded names of its parameter's sort.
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
