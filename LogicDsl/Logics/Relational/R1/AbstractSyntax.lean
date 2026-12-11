import LogicDsl.Logics.Relational.F0.AbstractSyntax

set_option doc.verso true

/-!
An expression in a relation algebra records a construction that can be
carried out on any facts having the specified positions. To represent
such an expression we need to know what each stage consumes, what
information it preserves, and which choices the author makes at that
stage.

Take the composition from the introduction apart. The *Cartesian
product* of employment and location makes every possible pairing. One
tuple might read Alice, clinic, lab, New Zealand. It has all the values
we need, but it gives the lab's country alongside employment at the
clinic. *Selection* lets us keep just the tuples whose second and third
positions agree. Alice, lab, lab, New Zealand passes that test.
*Projection* then extracts the first and fourth values. The two copies
of the workplace have done their job.

Which choices belong in the tree? For the product we need its two
operands in order. For the selection we need its input and a description
of the two values to compare. Selecting just employment at the lab
compares a position with a quoted name. Matching two workplaces compares
a position with another position of the same tuple. Giving each side of
the equality its own operand covers both cases.
-/

namespace LogicDsl.R1

/-- A value to compare in a selection. -/
inductive SelectionOperand where
  | position (index : Nat)
  | literal (value : String)
  deriving Repr

/-!
Projection needs an ordered list of positions. Extracting country and
then person would produce the reverse of our intended pair. We can store
numeric positions once the written labels have been resolved. Selection
and projection can take a product, or any other expression, as their
input. Each constructor therefore takes that input as a subtree. A
relation name terminates the tree.

There are also constructions that compare whole tuples. Union keeps the
tuples found in either of two relations. Difference keeps a left tuple
if it is absent from the right. Composition matches the last position on
the left to the first on the right and removes those positions. One
further operation will extend the algebra for graphs. Positive
transitive closure forms all endpoint pairs connected by one or more
edges of a binary relation. Together these operations let us pool trail
and shuttle edges, find routes using either, and exclude pairs whose
endpoints already have a direct connection.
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
The inputs to an expression come from named relations, but selection can
introduce an object name of its own. In M1 we will search for a domain
large enough to include every quoted object in our expressions. Even a
test that finds no matches still mentions its quoted object. Walking the
tree collects these names before any facts are available. In a selection
we inspect the comparison and then descend into the input.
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
An expression can now describe the whole calculation. To make a stage
reusable under a name we pair it with an F0 signature. Later uses of
that name see the labels in the signature. Leaving the body absent
declares a primitive relation whose tuples we can supply directly. Both
kinds of declaration can serve as leaves of a larger expression.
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
