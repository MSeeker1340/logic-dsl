import LogicDsl.Logics.Graph.G1
import LogicDsl.Logics.Graph.G1.Answers
import LogicDsl.Logics.Graph.Q2.Elaboration
import LogicDsl.Logics.Graph.Q2.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A query request uses the asserted G1 graph at that position in the
block. A Lean caller can supply a materialized graph explicitly.
When the request names the triple relation, it lists the graph's
edges with the declaration's labels. When it names a query, it
evaluates the patterns and formats the answers with the query's
output labels. G1 declarations and query definitions share a
namespace so the request identifies a single source.
-/
namespace LogicDsl.Q2

open Lean Elab Command

syntax "dsl" &"q2" "{" (q2Item ";")* "}" : command

private def elabItem (context : Context) (item : TSyntax `q2Item) :
    CoreM Context := do
  match item with
  | `(q2Item| $source:g1Item) =>
    if let some name := G1.declaredName source then
      discard (context.checkNewName name)
    return { context with input := ← G1.elabItem context.input source }
  | `(q2Item| $source:q2Definition) => elabDefinition context source
  | `(q2Item| #query $target:ident) =>
    if context.input.relation.any (fun relation => relation.1 ==
      Utilities.identifierName target) then
      let labels ← context.input.lookupRelation target
      let rows := context.input.graph.toList.map fun triple =>
        [triple.subject, .named triple.property, triple.object]
      logInfoAt item (G1.formatAnswers labels rows)
    else
      let query ← context.lookupQuery target
      logInfoAt item (G1.formatAnswers query.labels (query.answers
        context.input.graph))
    return context
  | _ => throwErrorAt item "unrecognized Q2 item"

elab_rules : command
  | `(dsl q2 { $[$items:q2Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : Context)

/-!
# Two matches for one person

Alice has two employment edges. One ends at the named lab and the
other at the blank workplace. Both employers have a location edge
to New Zealand. Follow each employment edge through the second
pattern and predict the two rows before projection. What happens
to the row count when the answer keeps only the person?
-/
dsl q2 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "works_at", "lab");
  OrgGraph("alice", "works_at", workplace);
  OrgGraph("lab", "located_in", "nz");
  OrgGraph(workplace, "located_in", "nz");
  def StaffMatches(person, org) :=
    OrgGraph(person, "works_at", org) ∧ OrgGraph(org, "located_in",
      "nz");
  def StaffInNewZealand(person) := π(person) StaffMatches;
  #query StaffMatches;
  #query StaffInNewZealand;
}

/-!
The full matches both bind {lit}`person` to {lit}`"alice"`, but bind
{lit}`org` to different nodes, {lit}`"lab"` and {lit}`_:workplace`. The
projected answer contains two rows with {lit}`person: "alice"`. Each
edge occurs once in the graph. The repetition comes from two different
matches that agree on the selected value.

Queries report values that satisfy patterns. A graph can also
come with requirements, and for those we want the assignments
where the requirement fails.
-/
end LogicDsl.Q2
