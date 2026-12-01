import LogicDsl.Logics.Relational.F0.Facts
import LogicDsl.Logics.Relational.R1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.R1

abbrev Rows := List (List String)
abbrev Instance := Std.HashMap String Rows

/-- Join on the final column of the left input and the initial column of the right input. -/
def join (left right : Rows) : Rows :=
  let rows := left.flatMap fun lhs =>
    right.filterMap fun
      | key :: suffix =>
        if lhs.getLast? == some key then some (lhs.dropLast ++ suffix) else none
      | [] => none
  rows.eraseDups

/-!
After processing a vertex, the relation includes every path whose interior
vertices come from the processed vertices. A vertex on a cycle can therefore
become reachable from itself.
-/

/-- Positive transitive closure of a binary relation. -/
def transitiveClosure (edges : Rows) : Rows :=
  let vertices := edges.flatten.eraseDups
  vertices.foldl (init := edges.eraseDups) fun paths vertex =>
    let incoming := paths.filter fun row => row.getLast? == some vertex
    let outgoing := paths.filter fun row => row.head? == some vertex
    (paths ++ join incoming outgoing).eraseDups

/-- Evaluate against the relations supplying the already available relations. -/
def Expr.eval (relations : Instance) : Expr → Rows
  | .relation name => relations[name]?.getD []
  | .project positions input =>
    let rows := input.eval relations
    (rows.map fun row => positions.filterMap (row[·]?)).eraseDups
  | .join left right => R1.join (left.eval relations) (right.eval relations)
  | .union left right => (left.eval relations ++ right.eval relations).eraseDups
  | .difference left right =>
    let excluded := right.eval relations
    (left.eval relations).filter fun row => !excluded.contains row
  | .closure input => transitiveClosure (input.eval relations)

/-- Compute all declared relations in source order, using facts for primitive relations. -/
def evaluate (declarations : Array Declaration) (facts : F0.FactSet) : Instance :=
  declarations.foldl (init := {}) fun relations declaration =>
    let name := declaration.signature.name
    let rows := match declaration.body with
      | none => facts.tuples name
      | some body => body.eval relations
    relations.insert name rows

end LogicDsl.R1
