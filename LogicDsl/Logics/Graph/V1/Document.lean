import LogicDsl.Logics.Graph.G1
import LogicDsl.Logics.Graph.G1.Answers
import LogicDsl.Logics.Graph.V1.Elaboration
import LogicDsl.Logics.Graph.V1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A validation request evaluates a named predicate on the asserted
graph at that point in the document. It uses the same answer
formatter as Q2, with the predicate parameters as column labels.
A later request uses any triples added in the meantime.
-/
namespace LogicDsl.V1

open Lean Elab Command
open LogicDsl.Utilities (identifierName)

syntax "dsl" &"v1" "{" (v1Item ";")* "}" : command

private def elabItem (context : Context) (item : TSyntax `v1Item) :
    CoreM Context := do
  match item with
  | `(v1Item| $source:g1Item) =>
    if let some name := G1.declaredName source then
      discard (context.checkNewName name)
    return { context with input := ← G1.elabItem context.input source }
  | `(v1Item| $source:v1Definition) => elabDefinition context source
  | `(v1Item| #validate $target:ident) =>
    let name := identifierName target
    let some predicate := context.predicates[name]?
      | throwErrorAt target "unknown validation predicate '{name}'"
    logInfoAt item (G1.formatAnswers predicate.parameters
      (predicate.violations context.input.graph))
    return context
  | _ => throwErrorAt item "unrecognized V1 item"

elab_rules : command
  | `(dsl v1 { $[$items:v1Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : Context)

/-!
# Who still needs an employer?

Alice and Ben each have a project assignment. Alice's employment
edge points to the blank workplace. For each person, first find a
project witness, then look for an employer witness. Which name
will the first report contain? For a project node, what does
the implication say when the node has no project
assignment of its own?
-/
dsl v1 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "assigned_to", "field_survey");
  OrgGraph("ben", "assigned_to", "sample_catalog");
  OrgGraph("alice", "works_at", workplace);
  def EmployerPresent(person) :=
    (∃ project, OrgGraph(person, "assigned_to", project)) →
    (∃ org, OrgGraph(person, "works_at", org));
  #validate EmployerPresent;
  OrgGraph("ben", "works_at", "clinic");
  #validate EmployerPresent;
}

/-!
The first report is {lit}`[{person: "ben"}]`. Ben has the project
witness {lit}`"sample_catalog"`, and there is no employment edge with
Ben as its subject yet. Alice has the blank workplace as a witness. For
nodes such as {lit}`"field_survey"`, the antecedent is false, so the
implication holds. Adding the edge from Ben to the clinic supplies his
missing witness and the report becomes {lit}`[]`.

# Choosing the input graph

Both {lit}`#query` in Q2 and {lit}`#validate` in V1 use the graph
asserted up to the request. A Lean caller who wants to account for
schema inferences can run {lit}`G2.materialize` first and pass the
resulting ontology's {lit}`graph` to {lit}`Q2.Query.answers` or
{lit}`V1.Predicate.violations`. For example, a query can then match a
derived affiliation edge. To expose memberships as edges, call
{lit}`exportGraph` on that ontology with the property name chosen for
those edges. The input graph determines which triples are available and,
for V1, which endpoints enter the validation domain.
-/
end LogicDsl.V1
