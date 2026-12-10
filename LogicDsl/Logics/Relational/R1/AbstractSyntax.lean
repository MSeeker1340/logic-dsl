import LogicDsl.Logics.Relational.F0.AbstractSyntax

set_option doc.verso true

/-!
A relational expression produces a set of tuples. Selection keeps the
tuples whose values satisfy a test. Projection chooses which positions
to keep. Cartesian product pairs every tuple on the left with every
tuple on the right.
-/

namespace LogicDsl.R1

/-- A value to compare in a selection. -/
inductive SelectionOperand where
  | position (index : Nat)
  | literal (value : String)
  deriving Repr

inductive Expr where
  | relation (name : String)
  | select (left right : SelectionOperand) (input : Expr)
  | project (positions : List Nat) (input : Expr)
  | product (left right : Expr)
  | compose (left right : Expr)
  | union (left right : Expr)
  | difference (left right : Expr)
  | closure (input : Expr)
  deriving Repr

/-- Literal values named in the expression's selection tests. -/
def Expr.constants : Expr → List String
  | .relation _ => []
  | .select left right input => [left, right].filterMap literal ++
    input.constants
  | .project _ input | .closure input => input.constants
  | .product left right | .compose left right | .union left right |
    .difference left right =>
    left.constants ++ right.constants
where
  literal : SelectionOperand → Option String
    | .position _ => none
    | .literal value => some value

/--
A body computes the relation. A signature alone introduces a primitive
relation.
-/
structure Declaration where
  signature : F0.Signature
  body : Option Expr := none
  deriving Repr

end LogicDsl.R1
