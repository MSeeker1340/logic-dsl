import LogicDsl.Logics.Relational.F0.AbstractSyntax

set_option doc.verso true

/-!
A relation expression describes how to obtain tuples from other
relations. To use a construction inside a larger one, we need to
remember the operation and the expressions that supply its operands. A
name is the simplest expression. Its tuples come from the relation
already declared under that name.

Consider the construction of person–country pairs. Cartesian product
concatenates an employment tuple with a location tuple. Selection keeps
the combined tuple if its two workplace positions agree. Projection
extracts the person and country in that order. Each stage can take the
preceding expression as its input. Selection can also compare a
workplace with a literal such as {lit}`"lab"`, so we give its operands
two constructors.
-/

namespace LogicDsl.R1

/-- A value to compare in a selection. -/
inductive SelectionOperand where
  | position (index : Nat)
  | literal (value : String)
  deriving Repr

/-!
Composition matches the last value of a left tuple with the first value
of a right tuple and drops the two matched positions. Union collects
tuples from either operand. Difference keeps the left tuples that are
absent on the right. On a binary relation of edges, positive transitive
closure collects pairs linked by one or more edges. Each operation
takes expressions as operands, so we can represent a whole construction
as a tree.
-/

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

/-!
Most of an expression describes positions and relations. The strings
quoted in selection tests also name individual objects. Later, when
choosing a domain for a model, we will need room for every such object.
We can collect their names now by visiting the operands.
-/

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

/-!
Both supplied and computed relations can appear by name in a later
expression. We give both an F0 signature. A computed relation also
carries the expression that will supply its tuples.
-/

/--
A body computes the relation. A signature alone introduces a primitive
relation.
-/
structure Declaration where
  signature : F0.Signature
  body : Option Expr := none
  deriving Repr

end LogicDsl.R1
