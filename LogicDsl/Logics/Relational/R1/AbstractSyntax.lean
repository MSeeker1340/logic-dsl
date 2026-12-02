import LogicDsl.Logics.Relational.F0.AbstractSyntax

set_option doc.verso true

/-!
A relational expression produces tuples. A projection stores positions in the
order it should return them. Composition matches the last position on the left
with the first position on the right.
-/

namespace LogicDsl.R1

inductive Expr where
  | relation (name : String)
  | project (positions : List Nat) (input : Expr)
  | compose (left right : Expr)
  | union (left right : Expr)
  | difference (left right : Expr)
  | closure (input : Expr)
  deriving Repr

/-- A body computes the relation. A signature alone introduces a primitive relation. -/
structure Declaration where
  signature : F0.Signature
  body : Option Expr := none
  deriving Repr

end LogicDsl.R1
