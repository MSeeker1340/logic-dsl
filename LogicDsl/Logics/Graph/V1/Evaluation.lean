import LogicDsl.Logics.Graph.G1.AbstractSyntax
import LogicDsl.Logics.Graph.V1.AbstractSyntax

set_option doc.verso true

/-!
The *validation domain* consists of the nodes occurring as subjects
or objects in the supplied graph. These nodes supply both the
parameter values and the existential witnesses. An edge property
by itself contributes no node to this domain. A blank endpoint
can serve as a value just like a named endpoint. An employer
witness must come from this graph and have the required incoming
employment edge. The check uses recorded edges at the request.

Given an assignment, we resolve each endpoint and test atom
membership. Implication fails just when its antecedent holds and
its consequent fails. For an existential we try the domain nodes
until the body holds for one of them. The assignment passed to
the body uses the new value for the binder, so a nested binder
with the same name shadows an outer one for that call.
-/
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

/-!
To report failures, enumerate the possible parameter values.
The empty parameter list has one assignment, with an empty row.
For each parameter, pair each tail assignment with every domain
node. The resulting row follows the parameter order.
-/
private def assignments (nodes : List Node) : List String → List (List
    Node × Assignment)
  | [] => [([], {})]
  | parameter :: rest =>
    (assignments nodes rest).flatMap fun (values, binding) =>
      nodes.map fun node => (node :: values, binding.insert parameter
        node)

/-!
The report keeps a row exactly when its assignment makes the
predicate false. In the employment requirement, this means the
graph supplies a project witness for the person and supplies
no employer witness.
-/
def Predicate.violations (predicate : Predicate) (graph : Graph) : List
    (List Node) :=
  let nodes := graph.nodes
  (assignments nodes predicate.parameters).filterMap fun (row,
    assignment) =>
    if predicate.body.holds graph nodes assignment then none else some
      row

/-!
The report can now name the values for which the check fails.
Adding an edge can change whether an assignment belongs in it.
-/
end LogicDsl.V1
