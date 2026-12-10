import LogicDsl.Logics.Relational.F0.Facts
import LogicDsl.Logics.Relational.R1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.R1

abbrev Tuples := List (List String)
abbrev Instance := Std.HashMap String Tuples

/--
The Cartesian product concatenates every left tuple with every right
tuple.
-/
def product (left right : Tuples) : Tuples :=
  (left.flatMap fun lhs => right.map (lhs ++ ·)).eraseDups

def SelectionOperand.value (tuple : List String) : SelectionOperand →
    Option String
  | .position index => tuple[index]?
  | .literal value => some value

/--
Selection compares two values from the tuple or the written literals.
-/
def SelectionOperand.matches (left right : SelectionOperand) (tuple :
    List String) : Bool :=
  match left.value tuple, right.value tuple with
  | some lhs, some rhs => lhs == rhs
  | _, _ => false

/--
Compose two relations by matching the last value of a left tuple with
the first value of a right tuple.
-/
def compose (left right : Tuples) : Tuples :=
  let tuples := left.flatMap fun lhs =>
    right.filterMap fun
      | first :: suffix =>
        if lhs.getLast? == some first then some (lhs.dropLast ++ suffix)
          else none
      | [] => none
  tuples.eraseDups

/-!
After processing a vertex, the relation includes every path whose
interior vertices come from the processed vertices. A vertex on a cycle
can therefore become reachable from itself.
-/

/--
Add the pairs obtained by composing paths through the given vertex.
-/
def extendThrough (paths : Tuples) (vertex : String) : Tuples :=
  let incoming := paths.filter fun tuple => tuple.getLast? == some
    vertex
  let outgoing := paths.filter fun tuple => tuple.head? == some vertex
  (paths ++ compose incoming outgoing).eraseDups

/-- Positive transitive closure of a binary relation. -/
def transitiveClosure (edges : Tuples) : Tuples :=
  let vertices := edges.flatten.eraseDups
  vertices.foldl (init := edges.eraseDups) extendThrough

/-- Evaluate an expression using the relations available so far. -/
def Expr.eval (relations : Instance) : Expr → Tuples
  | .relation name => relations[name]?.getD []
  | .select left right input => (input.eval relations).filter
    (left.matches right)
  | .project positions input =>
    let tuples := input.eval relations
    (tuples.map fun tuple => positions.filterMap (tuple[·]?)).eraseDups
  | .product left right => R1.product (left.eval relations) (right.eval
    relations)
  | .compose left right => R1.compose (left.eval relations) (right.eval
    relations)
  | .union left right => (left.eval relations ++ right.eval
    relations).eraseDups
  | .difference left right =>
    let excluded := right.eval relations
    (left.eval relations).filter fun tuple => !excluded.contains tuple
  | .closure input => transitiveClosure (input.eval relations)

/--
Compute all declared relations in source order, using facts for
primitive relations.
-/
def evaluate (declarations : Array Declaration) (facts : F0.FactSet) :
    Instance :=
  declarations.foldl (init := {}) fun relations declaration =>
    let name := declaration.signature.name
    let tuples := match declaration.body with
      | none => facts.tuples name
      | some body => body.eval relations
    relations.insert name tuples

end LogicDsl.R1
