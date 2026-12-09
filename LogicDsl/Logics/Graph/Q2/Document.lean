import LogicDsl.Logics.Graph.G1
import LogicDsl.Logics.Graph.G1.Answers
import LogicDsl.Logics.Graph.Q2.Elaboration
import LogicDsl.Logics.Graph.Q2.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.Q2

open Lean Elab Command

syntax "dsl" &"q2" "{" (q2Item ";")* "}" : command

private def elabItem (context : Context) (item : TSyntax `q2Item) : CoreM Context := do
  match item with
  | `(q2Item| $source:g1Item) =>
    if let some name := G1.declaredName source then
      discard (context.checkNewName name)
    return { context with input := ← G1.elabItem context.input source }
  | `(q2Item| $source:q2Definition) => elabDefinition context source
  | `(q2Item| #query $target:ident) =>
    if context.input.relation.any (fun relation => relation.1 == Utilities.identifierName target) then
      let labels ← context.input.lookupRelation target
      let rows := context.input.graph.toList.map fun triple =>
        [triple.subject, .named triple.property, triple.object]
      logInfoAt item (G1.formatAnswers labels rows)
    else
      let query ← context.lookupQuery target
      logInfoAt item (G1.formatAnswers query.labels (query.answers context.input.graph))
    return context
  | _ => throwErrorAt item "unrecognized Q2 item"

elab_rules : command
  | `(dsl q2 { $[$items:q2Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : Context)

/-!
The lab and the blank-node workplace each contribute one match for Alice.
Projection keeps both matches, even though they now have the same row.
-/
dsl q2 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "works_at", "lab");
  OrgGraph("alice", "works_at", workplace);
  OrgGraph("lab", "located_in", "nz");
  OrgGraph(workplace, "located_in", "nz");
  def StaffMatches(person, org) :=
    OrgGraph(person, "works_at", org) ∧ OrgGraph(org, "located_in", "nz");
  def StaffInNewZealand(person) := π(person) StaffMatches;
  #query StaffMatches;
  -- [{person: "alice", org: "lab"}, {person: "alice", org: _:workplace}]
  #query StaffInNewZealand;
  -- [{person: "alice"}, {person: "alice"}]
}

end LogicDsl.Q2
