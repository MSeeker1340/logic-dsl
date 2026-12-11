import Init.Data.List.Nat.Basic
import LogicDsl.Logics.Graph.G2.AbstractSyntax

set_option doc.verso true

/-!
The *closure* of the asserted ontology under G2's rules includes the
assertions and the consequences that follow by repeatedly applying
the rules. As in positive Datalog, a derived statement can become a
premise in a later round. Here we compute closure under six explicit
rules. G1's named-entailment theorem concerns its own interpretation
of asserted triples.

There are six rules here. Class inclusions compose, and a membership
passes from a narrower class to a broader one. Property inclusions
also compose, and an edge can acquire a broader property while
keeping its endpoints. Domain and range turn a matching edge into
a class membership for its subject or object, respectively.

For example, a {lit}`"works_at"` edge can give us an
{lit}`"affiliated_with"` edge by a subproperty statement. A range
statement about {lit}`"affiliated_with"` can then classify the
workplace, the object of the new edge. Each application takes two
premises. To compute a round, we try all ordered pairs and collect the
conclusions in a set.
-/
namespace LogicDsl.G2

private def derive : Statement → Statement → Option Statement
  | .subclass middle broader, .subclass narrower target =>
    if target == middle then some (.subclass narrower broader) else none
  | .subclass cls broader, .instanceOf node target =>
    if target == cls then some (.instanceOf node broader) else none
  | .subproperty middle broader, .subproperty narrower target =>
    if target == middle then some (.subproperty narrower broader) else
      none
  | .subproperty property broader, .triple edge =>
    if edge.property == property then some (.triple { edge with property
      := broader }) else none
  | .domain property cls, .triple edge =>
    if edge.property == property then some (.instanceOf edge.subject
      cls) else none
  | .range property cls, .triple edge =>
    if edge.property == property then some (.instanceOf edge.object cls)
      else none
  | _, _ => none

private def consequences (ontology : Ontology) : Ontology :=
  let statements := ontology.toList
  statements.foldl (init := {}) fun heads schema =>
    statements.foldl (init := heads) fun heads premise =>
      (derive schema premise).elim heads heads.insert

/-!
# Bounding the rounds

To justify recursion, we bound the possible conclusions using the
original assertions. Composing inclusions keeps the source of the
narrower premise and the target of the broader one. The sources
and targets therefore stay in their original lists in later rounds.
Relabeling an edge keeps its original endpoint pair and uses a
target from an asserted property inclusion. A membership rule uses
an edge endpoint or an existing member and puts it in a class
from an asserted subclass target, domain, or range. It follows
that every new member was already an endpoint or asserted member.
Pairing these finite lists covers what the rules can add.
-/
private def candidates (ontology : Ontology) : List Statement :=
  let statements := ontology.toList
  let edges := statements.filterMap fun
    | .triple edge => some edge
    | _ => none
  let propertyTargets := (statements.filterMap fun
    | .subproperty _ broader => some broader
    | _ => none).eraseDups
  let propertySources := (statements.filterMap fun
    | .subproperty narrower _ => some narrower
    | _ => none).eraseDups
  let classTargets := (statements.filterMap fun
    | .subclass _ broader => some broader
    | _ => none).eraseDups
  let classSources := (statements.filterMap fun
    | .subclass narrower _ => some narrower
    | _ => none).eraseDups
  let membershipClasses := (classTargets ++ statements.filterMap (fun
    | .domain _ cls | .range _ cls => some cls
    | _ => none)).eraseDups
  let members := (statements.flatMap fun
    | .triple edge => [edge.subject, edge.object]
    | .instanceOf node _ => [node]
    | _ => []).eraseDups
  let endpoints := (edges.map fun edge => (edge.subject,
    edge.object)).eraseDups
  let edgeHeads := endpoints.flatMap fun (subject, object) =>
    propertyTargets.map fun property => Statement.triple ⟨subject,
      property, object⟩
  let memberHeads := members.flatMap fun node => membershipClasses.map
    (Statement.instanceOf node)
  let classHeads := classSources.flatMap fun cls => classTargets.map
    (Statement.subclass cls)
  let propertyHeads := propertySources.flatMap fun property =>
    propertyTargets.map (Statement.subproperty property)
  edgeHeads ++ memberHeads ++ classHeads ++ propertyHeads

/-!
As in D1, we use the candidate list from the original assertions to
bound the recursion. At each call {lit}`remaining` contains the
candidates still absent from the accumulated ontology. The bounds above
place every missing conclusion among them.

Each round filters the remaining candidates to keep the conclusions
it can add. If that list is nonempty, the next call excludes at
least one candidate. The termination proof exhibits such a candidate
with its proof of membership, as required by Lean's preprocessing
of recursive calls through list operations. When the round finds
nothing new, the loop returns the accumulated ontology.
-/
private def saturate (ontology : Ontology) (remaining : List Statement)
    : Ontology :=
  let heads := consequences ontology
  let new := remaining.filter heads.contains
  if _grows : 0 < new.length then
    saturate (ontology.insertMany new) (remaining.filter fun statement
      => !heads.contains statement)
  else ontology
termination_by remaining.length
decreasing_by
  simp [new] at _grows
  obtain ⟨statement, available, derived⟩ := _grows
  rw [List.length_unattach, ← List.length_attach (l := remaining)]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨(⟨statement, available⟩ : { value // value ∈ remaining }), by
    simp,
    by simpa [heads] using derived⟩

/-!
*Materialization* computes and stores the consequences. We begin with
the asserted ontology and remove its statements from the candidate
list because they are already present. Lean checks the decreasing
measure for the loop. A general soundness and completeness theorem
relating these rules to a model semantics is a separate question.
-/
/-- Materialize the six selected positive inference rules. -/
def materialize (ontology : Ontology) : Ontology :=
  saturate ontology ((candidates ontology).filter fun statement =>
    !ontology.contains statement)

/-!
# Supplying edges to a graph consumer

In this example Alice works at the lab. The domain rule makes Alice a
member of {lit}`"person_class"`. Predict whether each graph view
contains an edge from Alice to that class labeled {lit}`"has_class"`.
-/
#eval
  let ontology : Ontology := .ofList [
    .triple ⟨.named "alice", "works_at", .named "lab"⟩,
    .domain "works_at" (.named "person_class")
  ]
  let closure := materialize ontology
  let edge : G1.Triple := ⟨.named "alice", "has_class", .named
    "person_class"⟩
  (closure.graph.contains edge, (closure.exportGraph
    "has_class").contains edge)

/-!
The result is {lit}`(false, true)`. The first view collects just the
ordinary edges. The second adds Alice's membership as an edge under the
property we supplied. We can also check the membership directly in a G2
document, where {lit}`instance_of` has its own syntax.
-/
end LogicDsl.G2
