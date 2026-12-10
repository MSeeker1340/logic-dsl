import Std.Data.HashSet

set_option doc.verso true

namespace LogicDsl.G1

/-!
A blank node has an identity within a graph. Even when its handle has
the same spelling as a quoted name, the two terms are distinct.
-/
inductive Node where
  | named (name : String)
  | blank (handle : String)
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

structure Triple where
  subject : Node
  property : String
  object : Node
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable

abbrev Graph := Std.HashSet Triple

/-- Nodes occurring as subjects or objects, each listed once. -/
def Graph.nodes (graph : Graph) : List Node :=
  (graph.toList.flatMap fun triple => [triple.subject,
    triple.object]).eraseDups

end LogicDsl.G1
