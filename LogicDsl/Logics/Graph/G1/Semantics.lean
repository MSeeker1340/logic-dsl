import LogicDsl.Logics.Graph.G1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.G1

/-!
A model interprets quoted names and supplies an edge relation for each
property. One choice of witnesses must satisfy all occurrences of the
same blank node.
-/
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

def Graph.entailsNamed (graph : Graph) (subject property object :
    String) : Prop :=
  ∀ (Domain : Type) (model : Interpretation Domain), graph.satisfiedBy
    model →
    model.edge property (model.named subject) (model.named object)

/-!
For a triple with quoted endpoints, membership suffices in every model.
For the converse, take the graph's terms as the domain and exactly its
triples as the edges. Each blank node can serve as its own witness in
this model.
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
