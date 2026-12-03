import LogicDsl.Logics.Relational.R1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Two expressions can yield the same relation even when their evaluations list
the tuples in different orders. We compare the results by asking whether the
same tuples belong to both.
-/

namespace LogicDsl.R1

/-- A composite tuple comes from two tuples with one shared connecting value. -/
theorem mem_compose {left right : Tuples} {tuple : List String} :
    tuple ∈ compose left right ↔
      ∃ first ∈ left, ∃ shared suffix, shared :: suffix ∈ right ∧
        first.getLast? = some shared ∧ tuple = first.dropLast ++ suffix := by
  simp only [compose, List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap]
  grind

/-- Projection keeps the selected positions of any input tuple. -/
theorem mem_eval_project (relations : Instance) (positions : List Nat)
    (input : Expr) (tuple : List String) :
    tuple ∈ (Expr.project positions input).eval relations ↔
      ∃ original ∈ input.eval relations, positions.filterMap (original[·]?) = tuple := by
  simp [Expr.eval]

/-- A tuple belongs to a union when it belongs to either operand. -/
theorem mem_eval_union (relations : Instance) (left right : Expr) (tuple : List String) :
    tuple ∈ (Expr.union left right).eval relations ↔
      tuple ∈ left.eval relations ∨ tuple ∈ right.eval relations := by
  simp [Expr.eval]

/-- A difference keeps the tuples present on the left and absent on the right. -/
theorem mem_eval_difference (relations : Instance) (left right : Expr) (tuple : List String) :
    tuple ∈ (Expr.difference left right).eval relations ↔
      tuple ∈ left.eval relations ∧ tuple ∉ right.eval relations := by
  simp [Expr.eval]

/-!
Suppose we take a trail and then either a trail or a shuttle. We can combine
the two choices for the second step first, or compute each of the two kinds
of path separately and take their union. In a composed tuple, the second
tuple comes from one of the two relations in either description.
-/

/-- Composition distributes over union in its right operand. -/
theorem mem_eval_compose_union (relations : Instance) (first second third : Expr)
    (tuple : List String) :
    tuple ∈ (Expr.compose first (.union second third)).eval relations ↔
      tuple ∈ (Expr.union (.compose first second) (.compose first third)).eval relations := by
  simp only [Expr.eval, mem_compose, List.mem_eraseDups, List.mem_append,
    or_and_right, exists_or, and_or_left]

/-!
Every original edge is already a path of length one. The closure computation
starts with these edges and keeps the paths it has found at each step.
-/

/-- Every input edge belongs to its positive transitive closure. -/
theorem mem_transitiveClosure_of_mem {edges : Tuples} {tuple : List String}
    (member : tuple ∈ edges) : tuple ∈ transitiveClosure edges := by
  unfold transitiveClosure
  apply List.foldlRecOn (motive := fun paths => tuple ∈ paths)
  · simpa only [List.mem_eraseDups] using member
  · intro paths alreadyPresent vertex _
    exact List.mem_eraseDups.mpr (List.mem_append_left _ alreadyPresent)

end LogicDsl.R1
