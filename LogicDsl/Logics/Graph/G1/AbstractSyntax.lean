import Std.Data.HashSet

set_option doc.verso true

/-!
A *triple* records a directed edge. Its subject is the source, its
property labels the edge, and its object is the target. In F0, the
relation name distinguished employment from location. In G1, we can
store both in one graph because each edge carries its own property.

A *blank node* gives the graph a way to refer repeatedly to an object
without giving it a name. Suppose Alice works somewhere in New Zealand.
We can record an employment edge to a blank node and a location edge
from that same node. Connecting the two edges requires preserving the
node's identity within the graph. We store a handle for that purpose
and use separate constructors for handles and names.
-/
namespace LogicDsl.G1

inductive Node where
  | named (name : String)
  | blank (handle : String)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

structure Triple where
  subject : Node
  property : String
  object : Node
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

/-!
A graph is a set of triples. As in F0, recording an identical fact twice
leaves membership unchanged. We can also collect the nodes incident
to its edges by taking subjects and objects and removing repetitions.
V1 will use those endpoints as the domain for validation.
-/
abbrev Graph := Std.HashSet Triple

/-- Nodes occurring as subjects or objects, each listed once. -/
def Graph.nodes (graph : Graph) : List Node :=
  (graph.toList.flatMap fun triple => [triple.subject,
    triple.object]).eraseDups

/-!
We can now recognize two occurrences of the same graph term. What
does their shared identity require of an interpretation?
-/
end LogicDsl.G1
