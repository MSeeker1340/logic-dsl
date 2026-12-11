import LogicDsl.Logics.Relational.R1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A law of relation algebra tells us when we may substitute one
construction for another under every interpretation of the inputs. To
prove such a law, pick an arbitrary tuple and show that each
construction contains it exactly when the other does. This compares
membership after elaboration. To replace an expression in a written
program we must also provide the position labels its callers expect. The
order in which Lean lists the member tuples plays no role. It also tells
us what evidence to look for in each direction of the proof.

For example, what would convince us that Alice and New Zealand belong to
the composition of employment and location? Exhibit an employment tuple
ending in a workplace and a location tuple starting with that same
workplace. Deleting the matched entries gives the claimed result.
Conversely, the evaluator emits a pair only when it finds just such a
match. We can forget which workplace supplied the pair in the result
while still using that workplace as a witness in the proof.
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

/-!
Selection and product have supplied our first two membership rules.
Selection requires an input member and a successful test. Product
membership supplies a tuple from each side, whose concatenation is the
proposed output. Composition needs a little more evidence. In
`mem_compose`, the right tuple has a head called `shared` and a suffix.
The final entry on the left must be that head. Expanding the two list
traversals in the evaluator exposes these witnesses, and membership
survives duplicate removal.
-/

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

/-!
In a projection we run this reasoning backward from a shorter tuple. To
establish that Alice occurs in the projection onto person, supply any
original tuple at the requested positions that projects to Alice. This
explains the two constructions of InCountry on *any* employment and
location facts. A member of the projection has a witness in the selected
product. Split that witness into its two input tuples. Selection equates
their workplace entries, exactly the shared value required by
composition. Conversely, any witness to composition gives a product
tuple that passes selection, and projecting keeps its person and
country. This equivalence follows from the operations, even if tomorrow
we change every fact. Union gives a different kind of evidence,
membership on either side, and difference requires membership on the
left together with absence on the right.
-/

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
# Distributing composition over union

Does `A · (B ∪ C)` give the same tuples as `(A · B) ∪ (A · C)`? Imagine
following a trail and then taking either a trail or a shuttle. On the
left we pool the two kinds of second leg before matching endpoints. On
the right we discover the two kinds of connection separately.

Take any member on the left. The composition rule gives us a first
tuple, a connecting value and a second tuple. Where did the second tuple
come from? If it came from B, the very same connecting value witnesses
membership in `A · B`. If it came from C, we have a witness for `A · C`.
Conversely, a witness from either branch supplies a second tuple in the
union. Even if both branches succeed we have established one membership
claim. This is the split into cases that Lean performs after the
simplifier expands composition and membership in an appended list.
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
# Why closure finds exactly the positive paths

The claim about closure also has two directions, but inspecting one
operation no longer suffices. The evaluator folds over the vertices,
whereas a path is built by taking successive edges. For every pair the
fold adds, we will construct a path. For every path, we will show the
final fold contains its endpoints. Each direction suggests a different
induction.

Start with a fact that lets the path-to-membership proof use the first
edge of a path. Every input edge remains in the result. Before the fold
it is still present after duplicate removal. At each step
`extendThrough` appends new pairs to the old ones, so a member before
the step remains a member afterward. This is why the motive of the first
fold proof asks only whether this particular tuple is present.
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
Next specialize the composition rule to an edge relation. A binary tuple
has exactly a source and a target. At vertex v the two matched tuples
therefore have shapes (source, v) and (v, target). Removing their shared
entries leaves exactly (source, target). This gives a precise
description of a step. Either a pair survived from before, or two old
pairs met at v. It also shows that every new tuple still has arity two,
so the same argument applies at the next vertex.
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
For the direction from paths to computed pairs we need more than
retention. Suppose v has been processed, and a pair *ending* at v is
added later. The final relation must still let us join that pair with a
pair starting at v. Call a relation closed through v when it contains
the result of every such join.

Why does processing another vertex w preserve this property? Consider
the case where the incoming path to v is new and the outgoing path is
old. The new path splits at w into an old prefix and an old suffix
ending at v. Join the suffix to the outgoing path using closure through
v in the old relation. Then join the prefix to this result at w in the
new step. If both paths are new through w, their old outer segments
already end and start at w, so the step through w joins them directly.
When w is v itself, any new pair ending at v uses an old pair already
ending there from the same source. The analogous fact holds for a pair
starting at v. Thus the very step that processes v closes the relation
through v. The fold lemma propagates this property once v has been
processed, however many vertices remain.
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
We can now specify a path independently of the evaluator. There are two
ways to build evidence that a positive path exists. Supply a single
edge, or supply an edge and a positive path for the rest of the journey.
There is no empty journey among these constructors. To concatenate two
such paths, induct on the first. Its first edge stays first, and the
second path follows whatever remains.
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

/-!
To recover a path from a computed pair, follow the fold with two claims
in hand. Every stored tuple still has two entries, and each stored pair
has a path in the original graph. An initial edge supplies a path of
length one. On an update, the binary shape lets us use the old-or-joined
membership rule. An old pair keeps its path. A new pair has two path
witnesses meeting at the same vertex, so the append lemma supplies their
concatenation.
-/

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
The reverse direction starts with a path and has to find its endpoints
in the computed relation. We can induct on the evidence for that path. A
single edge survives every step. In the longer case the induction
hypothesis supplies the endpoints of the tail in the final relation. The
first edge also survives. Its endpoint is a vertex of the input, hence
the final relation is closed through it. Joining there completes the
path. This explains why one pass over the vertices is enough.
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
# The least solution of the reachability equation

Chapter 4 used a rule for a single edge and another for an edge followed
by a reachable pair. Written in the algebra, the same alternatives give
the equation `X = Edge ∪ (Edge · X)`. Here X stands for a relation, and
equality means that the same pairs belong on both sides. A solution is a
fixed point. Why ask for the *least* solution? With only a loop at a,
the equation would allow a proposed solution to include (a, b). The loop
followed by that proposed pair reproduces it. There is no path from a to
b. Leastness excludes pairs supported only in this circular way.

The path theorem gives both parts of the proof. Splitting a positive
path at its first edge shows that its endpoints satisfy the equation.
Conversely, either alternative on the right constructs a positive path.
For leastness, take any other solution. The equation forces it to
contain every edge. Whenever it contains the endpoints of a path's tail,
the equation forces it to contain the pair obtained by prefixing the
first edge. By induction it contains every positive path, hence every
pair computed by R1.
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
`DISTINCT` counts each resulting person–country pair once.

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

/-!
Both SQL queries began with supplied tuples. Now keep the reachability
expression fixed, require the lab–station pair in Reach, and forbid that
pair in Direct. Could we discover edges that meet both requirements? To
pose that problem we need a language for requirements on the value of an
expression.
-/

end LogicDsl.R1
