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

open LogicDsl.F0 (FactSet)

private def Rule.accepts (rule : Rule) (complete : FactSet) (assignment : Q1.Assignment) : Bool :=
  rule.negative.all fun premise =>
    match D1.groundAtom assignment premise with
    | some ground => !complete.contains ground
    | none => false

/-- Close each stratum with the negated relations fixed at earlier levels. -/
def materialize (facts : FactSet) (program : StratifiedProgram) : FactSet :=
  let atoms := program.rules.flatMap fun rule => rule.toRule.atoms ++ rule.negative
  let domain := D1.programDomain facts atoms
  let level (rule : Rule) := program.level rule.head.relation
  let highest := program.rules.foldl (fun highest rule => max highest (level rule)) 0
  (List.range (highest + 1)).foldl (init := facts) fun complete current =>
    let rules := program.rules.filter (fun rule => level rule == current)
    let filteredRules := rules.map fun rule => (rule.toRule, rule.accepts complete)
    D1.materializeWhere complete domain filteredRules

end LogicDsl.D2
