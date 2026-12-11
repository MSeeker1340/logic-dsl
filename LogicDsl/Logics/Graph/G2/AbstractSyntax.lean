import LogicDsl.Logics.Graph.G1.AbstractSyntax

set_option doc.verso true

/-!
A *schema* states general relationships among classes and properties.
For example, a subclass statement says that members of a narrower
class also belong to a broader one. If a workplace belongs to the lab
class, and labs are organizations, we want to infer that the workplace
belongs to the organization class. A subproperty statement
lets us give an edge a broader label without changing its endpoints.
A domain statement classifies the subject of an edge with a
given label. A range statement classifies its object.

We could give certain edge labels special meanings. Here we keep
ordinary properties available for data, including a property spelled
{lit}`"subclass"`. An explicit subclass statement carries the rule that
an edge with that label lacks. Each kind of schema statement gets its
own constructor, alongside ordinary triples and class memberships. A set
of triples, memberships, and schema statements is an ontology.
-/
namespace LogicDsl.G2

open LogicDsl.G1 (Graph Node Triple)

inductive Statement where
  | triple (edge : Triple)
  | instanceOf (node classNode : Node)
  | subclass (narrower broader : Node)
  | subproperty (narrower broader : String)
  | domain (property : String) (classNode : Node)
  | range (property : String) (classNode : Node)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev Ontology := Std.HashSet Statement

/-!
An ontology can supply edges to a program that already accepts a G1
graph. {lit}`graph` collects ordinary triples. If a caller also wants to
read class memberships as edges, {lit}`exportGraph` takes a property
name to use for that encoding. The caller can choose {lit}`"has_class"`,
for example, and then look for edges with that label. Both functions
read the statements in the ontology they receive.
-/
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

/-!
We have a place to store each kind of statement. The surface forms
will tell us which constructor to use and which arguments it needs.
-/
end LogicDsl.G2
