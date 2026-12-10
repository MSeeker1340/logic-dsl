import Init.Data.List.Nat.Basic
import LogicDsl.Logics.Graph.G2.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.G2

/-!
Each rule matches two constructors. Domain and range use the source and
target of an edge, respectively. A conclusion in one round can serve as
a premise in the next round.
-/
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
An inclusion composes existing endpoints. An edge keeps its two
endpoints and can gain a property from an inclusion. Membership uses a
node from an edge or a previous membership, and a class from the
asserted statements. These bounds give a finite list of candidate
conclusions.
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
Each growing round removes at least one candidate from the remaining
list. When no candidate can be added, the loop returns the closure.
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

/-- Materialize the six selected positive inference rules. -/
def materialize (ontology : Ontology) : Ontology :=
  saturate ontology ((candidates ontology).filter fun statement =>
    !ontology.contains statement)

/-!
A graph consumer can use the ordinary edges directly. To supply
memberships as edges, the caller chooses which property to use.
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

end LogicDsl.G2
