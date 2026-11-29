import LogicDsl.Logics.Relational.D1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Matching a positive premise against known tuples extends an assignment.
A repeated variable must keep the value it already has. Joining the premises
this way supplies values for variables in the premises. The other binders
range over the program's finite domain.
-/

namespace LogicDsl.D1

open LogicDsl.F0 (FactSet GroundAtom)
open LogicDsl.Q1 (Assignment Term)

/-- Names in the input facts or in any rule atom, each listed once. -/
def programDomain (facts : FactSet) (atoms : List Q1.Atom) : List String :=
  let ruleConstants := atoms.flatMap fun atom =>
    atom.arguments.filterMap fun
      | .constant name => some name
      | .variable _ => none
  (Q1.activeDomain facts ++ ruleConstants).eraseDups

private def matchArguments (assignment : Assignment) (terms : List Term)
    (values : List String) : Option Assignment := do
  guard (terms.length == values.length)
  (terms.zip values).foldlM (init := assignment) fun assignment (term, value) =>
    match term with
    | .constant name => if name == value then some assignment else none
    | .variable name =>
      match assignment[name]? with
      | some previous => if previous == value then some assignment else none
      | none => some (assignment.insert name value)

/-- The partial assignments obtained by joining the rule's positive premises. -/
def Rule.assignments (rule : Rule) (facts : FactSet) : List Assignment :=
  rule.premises.foldl (init := [Assignment.empty]) fun assignments premise =>
    let tuples := facts.tuples premise.relation
    assignments.flatMap fun assignment =>
      tuples.filterMap (matchArguments assignment premise.arguments)

/-!
Each missing binder contributes one choice per name in the domain.
With no names, a quantified rule has no instance. A ground rule can
still fire when its premises hold, using the empty assignment.
-/

private def completeAssignment (binders domain : List String)
    (assignment : Assignment) : List Assignment :=
  let missing := binders.filter fun name => (assignment[name]?).isNone
  missing.foldl (init := [assignment]) fun assignments name =>
    assignments.flatMap fun candidate => domain.map (candidate.insert name)

/-- Substitute values for an atom's variables, if the assignment supplies them all. -/
def groundAtom (assignment : Assignment) (atom : Q1.Atom) : Option GroundAtom := do
  let arguments ← atom.arguments.mapM (Q1.Term.value assignment)
  return ⟨atom.relation, arguments⟩

/-- Heads derived in one round from the given fact set over the fixed domain. -/
def Rule.consequences (rule : Rule) (facts : FactSet) (domain : List String)
    (accept : Assignment → Bool := fun _ => true) : List GroundAtom :=
  let assignments := (rule.assignments facts).flatMap (completeAssignment rule.binders domain)
  assignments.filterMap fun assignment =>
    if accept assignment then groundAtom assignment rule.head else none

/-!
Each round adds heads and preserves every fact already known. The
program domain stays fixed across rounds, so every new tuple uses its
names. For a head of arity k over n names there are at most
n to the power k candidate tuples. Summing over the heads bounds the
number of strict growth rounds. D2 uses the same iteration with a fixed
test on each assignment.
-/

/-- Close the facts under the rules with a fixed domain containing all their names. -/
def materializeWhere (facts : FactSet) (domain : List String)
    (rules : List (Rule × (Assignment → Bool))) : FactSet :=
  let bound := (rules.map fun (rule, _) => domain.length ^ rule.head.arguments.length).sum
  let rec close (rounds : Nat) (current : FactSet) : FactSet :=
    match rounds with
    | 0 => current
    | rounds + 1 =>
      let next := rules.foldl (init := current) fun known (rule, accept) =>
        (rule.consequences current domain accept).foldl (·.insert ·) known
      if next.size == current.size then current else close rounds next
  close bound facts

/-- The least fact set containing the inputs and closed under the positive rules. -/
def materialize (facts : FactSet) (rules : List Rule) : FactSet :=
  let domain := programDomain facts (rules.flatMap Rule.atoms)
  materializeWhere facts domain (rules.map fun rule => (rule, fun _ => true))

end LogicDsl.D1
