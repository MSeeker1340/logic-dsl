import LogicDsl.Logics.Graph.G1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.G2

open LogicDsl.G1 (Graph Node Triple)

/-!
An ordinary triple carries a property name. Schema statements and class
memberships have their own constructors, so their meaning follows from
their form.
-/
inductive Statement where
  | triple (edge : Triple)
  | instanceOf (node classNode : Node)
  | subclass (narrower broader : Node)
  | subproperty (narrower broader : String)
  | domain (property : String) (classNode : Node)
  | range (property : String) (classNode : Node)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev Ontology := Std.HashSet Statement

/-- Collect the ordinary edges already present in an ontology. -/
def Ontology.graph (ontology : Ontology) : Graph :=
  .ofList (ontology.toList.filterMap fun
    | .triple edge => some edge
    | _ => none)

/--
Collect ordinary edges and encode class memberships with the caller's
property name.
-/
def Ontology.exportGraph (ontology : Ontology) (membershipProperty :
    String) : Graph :=
  .ofList (ontology.toList.filterMap fun
    | .triple edge => some edge
    | .instanceOf node classNode => some ⟨node, membershipProperty,
      classNode⟩
    | _ => none)

end LogicDsl.G2
