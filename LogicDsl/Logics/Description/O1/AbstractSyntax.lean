set_option doc.verso true

namespace LogicDsl.O1

/--
A concept describes a subset of the domain. A role name labels a binary
relation.
-/
inductive Concept where
  | named (name : String)
  | top
  | bottom
  | neg (body : Concept)
  | conj (left right : Concept)
  | disj (left right : Concept)
  | some (role : String) (filler : Concept)
  | all (role : String) (filler : Concept)
  deriving Repr, BEq

/--
Every member of the sub-concept must also belong to the super-concept.
-/
structure Inclusion where
  sub : Concept
  sup : Concept
  deriving Repr

end LogicDsl.O1
