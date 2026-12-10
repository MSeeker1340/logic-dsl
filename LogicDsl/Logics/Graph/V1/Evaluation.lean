import LogicDsl.Logics.Graph.G1.AbstractSyntax
import LogicDsl.Logics.Graph.V1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.V1

open LogicDsl.G1 (Graph Node)

abbrev Assignment := Std.HashMap String Node

def Term.value (assignment : Assignment) : Term → Option Node
  | .named name => some (.named name)
  | .variable name => assignment[name]?

private def Formula.holds (graph : Graph) (nodes : List Node)
    (assignment : Assignment) :
    Formula → Bool
  | .atom subject property object =>
    match subject.value assignment, object.value assignment with
    | some subject, some object => graph.contains ⟨subject, property,
      object⟩
    | _, _ => false
  | .and left right => left.holds graph nodes assignment && right.holds
    graph nodes assignment
  | .implies left right => !left.holds graph nodes assignment ||
    right.holds graph nodes assignment
  | .existsNode binder body =>
    nodes.any fun node => body.holds graph nodes (assignment.insert
      binder node)

private def assignments (nodes : List Node) : List String → List (List
    Node × Assignment)
  | [] => [([], {})]
  | parameter :: rest =>
    (assignments nodes rest).flatMap fun (values, binding) =>
      nodes.map fun node => (node :: values, binding.insert parameter
        node)

/-!
The domain consists of the subject and object nodes in the supplied
graph. The report keeps the assignments where the predicate is false. In
the employment example, that means a project assignment exists and an
employer witness is missing.
-/
def Predicate.violations (predicate : Predicate) (graph : Graph) : List
    (List Node) :=
  let nodes := graph.nodes
  (assignments nodes predicate.parameters).filterMap fun (row,
    assignment) =>
    if predicate.body.holds graph nodes assignment then none else some
      row

end LogicDsl.V1
