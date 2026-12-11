import LogicDsl.Logics.Relational.R1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
An algebraic law lets us replace one construction with another wherever
we need its result. Agreement on one set of employment facts leaves
open what happens when those facts change. We want the two expressions
to contain the same tuples for every interpretation. This also gives us
a way to state equality of results even when Lean enumerates their
members in different orders.

We begin by characterizing membership for the tuple operations. For
composition a claim about one output tuple becomes a claim about two
input tuples and the value where they meet. For projection we need an
original tuple whose selected positions give the output. These
descriptions let us reason about witnesses without tracing the order in
which the evaluator visits them.
-/

namespace LogicDsl.R1

/-- A selection keeps precisely the input tuples that pass its test. -/
theorem mem_eval_select (relations : Instance) (left right :
    SelectionOperand)
    (input : Expr) (tuple : List String) :
    tuple ∈ (Expr.select left right input).eval relations ↔
      tuple ∈ input.eval relations ∧ left.matches right tuple = true :=
        by
  simp [Expr.eval]

/-- A product tuple concatenates one tuple from each operand. -/
theorem mem_product {left right : Tuples} {tuple : List String} :
    tuple ∈ product left right ↔
      ∃ first ∈ left, ∃ second ∈ right, tuple = first ++ second := by
  simp [product, eq_comm]

/--
A composite tuple comes from two tuples with one shared connecting
value.
-/
theorem mem_compose {left right : Tuples} {tuple : List String} :
    tuple ∈ compose left right ↔
      ∃ first ∈ left, ∃ shared suffix, shared :: suffix ∈ right ∧
        first.getLast? = some shared ∧ tuple = first.dropLast ++ suffix
          := by
  simp only [compose, List.mem_eraseDups, List.mem_flatMap,
    List.mem_filterMap]
  grind

/-- Projection keeps the selected positions of any input tuple. -/
theorem mem_eval_project (relations : Instance) (positions : List Nat)
    (input : Expr) (tuple : List String) :
    tuple ∈ (Expr.project positions input).eval relations ↔
      ∃ original ∈ input.eval relations, positions.filterMap
        (original[·]?) = tuple := by
  simp [Expr.eval]

/-- A tuple belongs to a union when it belongs to either operand. -/
theorem mem_eval_union (relations : Instance) (left right : Expr) (tuple
    : List String) :
    tuple ∈ (Expr.union left right).eval relations ↔
      tuple ∈ left.eval relations ∨ tuple ∈ right.eval relations := by
  simp [Expr.eval]

/--
A difference keeps the tuples present on the left and absent on the
right.
-/
theorem mem_eval_difference (relations : Instance) (left right : Expr)
    (tuple : List String) :
    tuple ∈ (Expr.difference left right).eval relations ↔
      tuple ∈ left.eval relations ∧ tuple ∉ right.eval relations := by
  simp [Expr.eval]

/-!
Suppose we take a trail and then either a trail or a shuttle. We can
combine the two choices for the second step first, or compute each of
the two kinds of path separately and take their union. In a composed
tuple, the second tuple comes from one of the two relations in either
description.
-/

/-- Composition distributes over union in its right operand. -/
theorem mem_eval_compose_union (relations : Instance) (first second
    third : Expr)
    (tuple : List String) :
    tuple ∈ (Expr.compose first (.union second third)).eval relations ↔
      tuple ∈ (Expr.union (.compose first second) (.compose first
        third)).eval relations := by
  simp only [Expr.eval, mem_compose, List.mem_eraseDups,
    List.mem_append,
    or_and_right, exists_or, and_or_left]

/-!
For closure we want to prove that a computed pair belongs exactly when
a positive path connects its endpoints. Every step must preserve a path
for each pair it adds. In the other direction, we need to show that
paths meeting at a processed vertex can still be joined after all the
other vertices have been processed.

Every original edge is already a path of length one. The closure
computation starts with these edges and keeps the paths it has found at
each step.
-/

/-- Every input edge belongs to its positive transitive closure. -/
theorem mem_transitiveClosure_of_mem {edges : Tuples} {tuple : List
    String}
    (member : tuple ∈ edges) : tuple ∈ transitiveClosure edges := by
  unfold transitiveClosure
  apply List.foldlRecOn (motive := fun paths => tuple ∈ paths)
  · simpa only [List.mem_eraseDups] using member
  · intro paths alreadyPresent vertex _
    exact List.mem_eraseDups.mpr (List.mem_append_left _ alreadyPresent)

/-!
For binary input every tuple has the form `[source, target]`.
Specializing `mem_compose` to that shape gives just two ways to
be present after processing a vertex. A pair was already present, or
its two endpoints were connected through that vertex.
-/

/-- The tuples of a binary relation each have two positions. -/
def IsBinary (tuples : Tuples) : Prop :=
  ∀ tuple ∈ tuples, ∃ source target, tuple = [source, target]

private theorem mem_extendThrough {paths : Tuples} (binary : IsBinary
    paths)
    (vertex : String) (tuple : List String) :
    tuple ∈ extendThrough paths vertex ↔
      tuple ∈ paths ∨ ∃ source target, [source, vertex] ∈ paths ∧
        [vertex, target] ∈ paths ∧ tuple = [source, target] := by
  simp only [extendThrough, List.mem_eraseDups, List.mem_append,
    mem_compose,
    List.mem_filter, beq_iff_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨first, ⟨left, last⟩, shared, suffix, ⟨right, head⟩,
    matchesAt, output⟩
    obtain ⟨source, middle, rfl⟩ := binary first left
    obtain ⟨middleRight, target, shape⟩ := binary (shared :: suffix)
      right
    refine ⟨source, target, ?_, ?_, ?_⟩
    all_goals grind
  · rintro ⟨source, target, left, right, rfl⟩
    exact ⟨[source, vertex], ⟨left, rfl⟩, vertex, [target], ⟨right,
      rfl⟩, rfl, rfl⟩

private theorem extendThrough_isBinary {paths : Tuples} (binary :
    IsBinary paths)
    (vertex : String) : IsBinary (extendThrough paths vertex) := by
  grind [IsBinary, mem_extendThrough]

private theorem pair_mem_extendThrough {paths : Tuples} (binary :
    IsBinary paths)
    (vertex source target : String) :
    [source, target] ∈ extendThrough paths vertex ↔
      [source, target] ∈ paths ∨ [source, vertex] ∈ paths ∧ [vertex,
        target] ∈ paths := by
  simp [mem_extendThrough binary vertex]

/-!
Once the evaluator has processed a vertex, any two known paths meeting
there can be combined. This remains true when it processes the next
vertex. For example, if only the first path is new, it arrives through
the new vertex and then continues to the old vertex. Combine that last
part with the second path using the old vertex first. The resulting
path can then be joined through the new vertex.
-/

private def ClosedThrough (paths : Tuples) (vertex : String) : Prop :=
  ∀ source target, [source, vertex] ∈ paths → [vertex, target] ∈ paths →
    [source, target] ∈ paths

private theorem closedThrough_extend {paths : Tuples} (binary : IsBinary
    paths)
    {vertex pivot : String} (closed : pivot = vertex ∨ ClosedThrough
      paths pivot) :
    ClosedThrough (extendThrough paths vertex) pivot := by
  simp only [ClosedThrough, pair_mem_extendThrough binary] at closed ⊢
  grind

private theorem closedThrough_fold (vertices : List String) {paths :
    Tuples}
    (binary : IsBinary paths) (pivot : String)
    (ready : pivot ∈ vertices ∨ ClosedThrough paths pivot) :
    ClosedThrough (vertices.foldl extendThrough paths) pivot := by
  induction vertices generalizing paths with
  | nil => simpa using ready
  | cons vertex rest ih =>
    apply ih (extendThrough_isBinary binary vertex)
    grind [closedThrough_extend]

/-!
To see that every computed pair represents a genuine path, we can
follow the evaluator. Each initial pair represents a single edge. When
the evaluator joins two pairs, concatenate their paths. Induction on
the first path justifies concatenation, since its first edge can still
be taken before following the combined remainder.
-/

/--
A positive path is a single edge or an edge followed by a positive path.
-/
inductive PositivePath (edge : String → String → Prop) : String → String
    → Prop where
  | single {source target} : edge source target → PositivePath edge
    source target
  | step {source middle target} :
      edge source middle → PositivePath edge middle target →
        PositivePath edge source target

private theorem PositivePath.append {edge : String → String → Prop}
    {source middle target : String} (first : PositivePath edge source
      middle)
    (second : PositivePath edge middle target) : PositivePath edge
      source target := by
  induction first with
  | single edge => exact .step edge second
  | step edge _ ih => exact .step edge (ih second)

private theorem positivePath_of_mem_closure {edges : Tuples} (binary :
    IsBinary edges)
    {source target : String} (member : [source, target] ∈
      transitiveClosure edges) :
    PositivePath (fun a b => [a, b] ∈ edges) source target := by
  suffices invariant : IsBinary (transitiveClosure edges) ∧
      (∀ a b, [a, b] ∈ transitiveClosure edges →
        PositivePath (fun x y => [x, y] ∈ edges) a b) from
    invariant.2 source target member
  unfold transitiveClosure
  apply List.foldlRecOn (motive := fun paths =>
    IsBinary paths ∧ (∀ a b, [a, b] ∈ paths → PositivePath (fun x y =>
      [x, y] ∈ edges) a b))
  · simp only [IsBinary, List.mem_eraseDups] at binary ⊢
    exact ⟨binary, fun _ _ edge => .single edge⟩
  · rintro paths ⟨pathsBinary, sound⟩ vertex _
    refine ⟨extendThrough_isBinary pathsBinary vertex, ?_⟩
    simp only [pair_mem_extendThrough pathsBinary]
    exact fun a b found => found.elim (sound a b) fun ⟨left, right⟩ =>
      (sound a vertex left).append (sound vertex b right)

/-!
For the converse, follow the path one edge at a time. Its first edge
places the intermediate vertex among the vertices processed by the
evaluator. The closure can therefore join that edge to the rest of the
path.
-/

/--
The evaluator returns a pair exactly when there is a positive path for
it.
-/
theorem mem_transitiveClosure_iff_positivePath {edges : Tuples} (binary
    : IsBinary edges)
    {source target : String} :
    [source, target] ∈ transitiveClosure edges ↔
      PositivePath (fun a b => [a, b] ∈ edges) source target := by
  refine ⟨positivePath_of_mem_closure binary, ?_⟩
  intro path
  induction path with
  | single edge => exact mem_transitiveClosure_of_mem edge
  | @step source middle target edge _ rest =>
    have processed : middle ∈ edges.flatten.eraseDups := by
      simp only [List.mem_eraseDups, List.mem_flatten]
      exact ⟨[source, middle], edge, by simp⟩
    have closed := closedThrough_fold (paths := edges.eraseDups) _
      (by simpa only [IsBinary, List.mem_eraseDups] using binary) middle
        (Or.inl processed)
    exact closed source target (mem_transitiveClosure_of_mem edge) rest

/-!
A fixed point of the reachability equation satisfies
`X = Edge ∪ (Edge · X)`, where equality means agreement on every pair.
The path characterization gives both directions of the equation.
Chapter 4 expressed the same equation with two Datalog rules. Any
solution must contain the single edges. If it contains a path’s tail,
the equation also makes it contain the pair obtained by adding the
first edge. Induction on paths then gives leastness.
-/

/-- The relation satisfies the reachability equation for these edges. -/
def IsReachabilityFixedPoint (edges : Tuples) (reach : String → String →
    Prop) : Prop :=
  ∀ source target, reach source target ↔
    [source, target] ∈ edges ∨ ∃ middle, [source, middle] ∈ edges ∧
      reach middle target

/--
R1 computes the least fixed point of the reachability equation over
binary input.
-/
theorem transitiveClosure_isLeastFixedPoint (edges : Tuples) (binary :
    IsBinary edges) :
    let reach := fun source target => [source, target] ∈
      transitiveClosure edges
    IsReachabilityFixedPoint edges reach ∧
      ∀ other, IsReachabilityFixedPoint edges other →
        ∀ source target, reach source target → other source target := by
  constructor
  · intro source target
    simp only [mem_transitiveClosure_iff_positivePath binary]
    constructor
    · intro path
      cases path with
      | single edge => exact Or.inl edge
      | step edge rest => exact Or.inr ⟨_, edge, rest⟩
    · rintro (edge | ⟨_, edge, rest⟩)
      · exact .single edge
      · exact .step edge rest
  · intro other fixed source target reached
    have path := positivePath_of_mem_closure binary reached
    clear reached
    induction path with
    | single edge => exact (fixed _ _).mpr (Or.inl edge)
    | step edge _ ih => exact (fixed _ _).mpr (Or.inr ⟨_, edge, ih⟩)

/-!
# Sidenote on relational database design

Suppose the clinic moves to another country. Alice and Bob both work
there. In the employment example, we can change the clinic's country in
`Located` once. The next `InCountry` query uses the new country for both
clinic employees. Alice also keeps her New Zealand result through the
lab. Storing employment and location separately saves us from repeating
the clinic's country for every employee. This illustrates how Codd's
relational model uses operations on relations to reason about
redundancy.
[Codd's 1970 paper](https://research.ibm.com/publications/a-relational-model-of-data-for-large-shared-data-banks)

In SQL, we can store the same facts as rows in two tables,
`works(person, org)` and `located(org, country)`. For instance,
`Works("alice", "lab")` gives one row of `works` with `alice` in the
`person` column and `lab` in the `org` column. With all the example
facts in place, the query below computes `Works · Located`. `AS` gives
each table a short name, so `w.person` means the `person` column of
`works`. `JOIN … ON` matches rows with the same organization. `SELECT`
keeps the person and country from each match. This is the same product,
selection, and projection we used to define `InCountry` in R1.
`DISTINCT` counts each resulting pair once.

```
SELECT DISTINCT w.person, l.country
FROM works AS w
JOIN located AS l ON w.org = l.org;
```

Before the clinic moves, Alice's lab and clinic matches both yield the
row `('alice', 'nz')`. Plain `SELECT` returns both copies. `SELECT
DISTINCT` keeps one copy of each person–country pair, as R1 does. The
same idea handles `π(person) Works`. In SQL, `SELECT DISTINCT person
FROM works` keeps each person once, even if they work at several
organizations.
[PostgreSQL SELECT reference](https://www.postgresql.org/docs/18/sql-select.html)

## Indirect connections in SQL

Store the trail and shuttle facts as `trail(src, dst)` and `shuttle(src,
dst)`. The first `UNION` below combines their rows to give `Direct`,
counting any shared pair once. `WITH` names two intermediate results,
`direct` and `reach`, each with columns `src` and `dst`. `RECURSIVE`
lets the second `SELECT` in `reach` use the new pairs from the preceding
round. The final `EXCEPT` keeps pairs in `reach` that are absent from
`direct`.

```
WITH RECURSIVE direct(src, dst) AS (
  SELECT src, dst FROM trail
  UNION
  SELECT src, dst FROM shuttle
), reach(src, dst) AS (
  SELECT src, dst FROM direct
  UNION
  SELECT d.src, r.dst
  FROM direct AS d JOIN reach AS r ON d.dst = r.src
)
SELECT src, dst FROM reach
EXCEPT
SELECT src, dst FROM direct;
```

`reach` starts with the single-edge pairs. The join matches the end of a
direct edge (`d.dst`) to the start of a newly found path (`r.src`). For
instance, it joins lab → library to library → museum and returns lab →
museum by selecting `d.src` and `r.dst`. The recursive `UNION` adds each
pair at most once. Even with cycles, there are only finitely many pairs,
so a round eventually adds none. This computes the least fixed point of
`X = Direct ∪ (Direct · X)`, the relation R1 calls `Direct⁺`.
[PostgreSQL recursive queries](https://www.postgresql.org/docs/18/queries-with.html#QUERIES-WITH-RECURSIVE)

The result corresponds to `Reach ∖ Direct`. It omits lab → museum
because the shuttle connects them directly. It includes lab → station,
which has a path through the museum and the park and has no direct
connection.
[PostgreSQL set operations](https://www.postgresql.org/docs/18/queries-union.html)
-/

end LogicDsl.R1
