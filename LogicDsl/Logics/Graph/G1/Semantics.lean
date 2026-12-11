import LogicDsl.Logics.Graph.G1.AbstractSyntax

set_option doc.verso true

/-!
An *interpretation* gives each name a domain element and each property
a binary relation on the domain. To satisfy a graph, it must also
supply a witness for each blank handle. One choice of witnesses serves
the entire graph. The element at the end of Alice's employment edge
must therefore be the element at the start of the location edge.

The term constructors keep names and handles distinct in the recorded
graph. An interpretation may still send different terms to the same
element. The requirement on a repeated handle is that its occurrences
all receive the same element.
-/
namespace LogicDsl.G1

structure Interpretation (Domain : Type) where
  named : String → Domain
  edge : String → Domain → Domain → Prop

def Node.denote (model : Interpretation Domain) (witnesses : String →
    Domain) : Node → Domain
  | .named name => model.named name
  | .blank handle => witnesses handle

def Graph.satisfiedBy (graph : Graph) (model : Interpretation Domain) :
    Prop :=
  ∃ witnesses, ∀ triple ∈ graph,
    model.edge triple.property (triple.subject.denote model witnesses)
      (triple.object.denote model witnesses)

/-!
A graph *entails* a triple with named endpoints if every interpretation
satisfying the graph contains the indicated edge between the elements
denoted by those names. We can ask, for example, whether every model
places a particular named lab in New Zealand.
-/
def Graph.entailsNamed (graph : Graph) (subject property object :
    String) : Prop :=
  ∀ (Domain : Type) (model : Interpretation Domain), graph.satisfiedBy
    model →
    model.edge property (model.named subject) (model.named object)

/-!
In G1, entailment for named endpoints comes down to membership. If the
graph contains the triple, satisfaction gives the edge in every model.
For the converse, use {lit}`Node` as the domain, interpret each name as
its named term, and give each blank handle its blank term as a witness.
Use graph membership as the model's edge relation. Every asserted triple
holds there because each endpoint denotes itself. An entailed named edge
must hold in this model too, so it belongs to the graph. Any missing
named triple thus has a countermodel.

This theorem gives the meaning of membership checks on named triples.
A document can also inspect triples containing its own blank handles.
To write both requests, we need a way to distinguish the two kinds of
endpoint on the page.
-/
theorem Graph.entailsNamed_iff_mem (graph : Graph) (subject property
    object : String) :
    graph.entailsNamed subject property object ↔
      (⟨.named subject, property, .named object⟩ : Triple) ∈ graph := by
  constructor
  · intro entails
    let model : Interpretation Node := ⟨Node.named, fun p s o =>
      ⟨s, p, o⟩ ∈ graph⟩
    exact entails Node model ⟨Node.blank, by
      intro triple present
      have denotes (node : Node) : node.denote model Node.blank = node
        := by
        cases node <;> rfl
      simpa [model, denotes] using present⟩
  · intro present Domain model satisfied
    obtain ⟨witnesses, holds⟩ := satisfied
    exact holds _ present

end LogicDsl.G1
