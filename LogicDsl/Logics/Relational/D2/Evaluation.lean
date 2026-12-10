import LogicDsl.Logics.Relational.D1.Evaluation
import LogicDsl.Logics.Relational.D2.Stratification

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Process the strata in order. By the time a negative premise is used,
its relation's rules have finished. The absence test can therefore use
the same fact set throughout the closure of the current stratum.
Every stratum uses the same domain, including names mentioned by rules
in later strata.
-/

namespace LogicDsl.D2

open LogicDsl.F0 (FactSet GroundAtom)

private def Rule.negativesHold (rule : Rule) (complete : FactSet)
    (assignment : Q1.Assignment) : Bool :=
  rule.negative.all fun premise =>
    match D1.groundAtom assignment premise with
    | some ground => !complete.contains ground
    | none => false

private def Rule.oneStepConsequences (rule : Rule) (current complete :
    FactSet)
    (domain : List String) : List GroundAtom :=
  let partialAssignments := D1.joinAtoms current rule.premises
  let assignments := partialAssignments.flatMap (D1.completeAssignment
    rule.binders domain)
  assignments.filterMap fun assignment =>
    if rule.negativesHold complete assignment then D1.groundAtom
      assignment rule.head else none

private def closeStratum (complete : FactSet) (domain : List String)
    (rules : List Rule) : FactSet :=
  let bound := D1.headTupleBound domain (rules.map (·.head))
  let rec close (current : FactSet) : Nat → FactSet
    | 0 => current
    | rounds + 1 =>
      let heads := rules.flatMap (·.oneStepConsequences current complete
        domain)
      if heads.all current.contains then current
      else close (current.insertMany heads) rounds
  close complete bound

/--
Close each stratum with the negated relations fixed at earlier levels.
-/
def materialize (facts : FactSet) (program : StratifiedProgram) :
    FactSet :=
  let atoms := program.rules.flatMap fun rule => rule.toRule.atoms ++
    rule.negative
  let domain := D1.programDomain facts atoms
  let level (rule : Rule) := program.level rule.head.relation
  let highest := program.rules.foldl (fun highest rule =>
    max highest (level rule)) 0
  (List.range (highest + 1)).foldl (init := facts) fun complete current
    =>
    let rules := program.rules.filter (fun rule => level rule ==
      current)
    closeStratum complete domain rules

end LogicDsl.D2
