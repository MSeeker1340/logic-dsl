import LogicDsl.Logics.Relational.D2.AbstractSyntax
import Std.Data.HashMap.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Imagine a rule that derives Blocked(d) only after finding a path.
Testing for its absence while that rule is still deriving facts could
let Allowed(a, d) enter the result too early. We need to schedule
relations according to which rules depend on them.

Draw an edge from each premise relation to the head relation. Reach
depends positively on itself, so that edge allows the two ends to have
equal levels. For the Allowed rule, its head may share a level with
Reach, but must come strictly after Blocked. In the document below,
all blockages are asserted. Giving Reach and Blocked level zero and
Allowed level one satisfies its requirements.

Each vertex represents a relation, and a relation with no constraints
can start at level zero. Store zero on a positive edge and one on a
negative edge. The head's level must be at least the premise's level
plus this weight. If Blocked in turn depended positively on Allowed,
following the two edges around the cycle would require Blocked to be
strictly higher than itself. Such rules have no stratification.
-/

namespace LogicDsl.D2

private structure Dependency where
  premise : String
  head : String
  gap : Nat

private def Rule.dependencies (rule : Rule) : List Dependency :=
  let forPremise (gap : Nat) (atom : Q1.Atom) : Dependency :=
    ⟨atom.relation, rule.head.relation, gap⟩
  rule.premises.map (forPremise 0) ++ rule.negative.map (forPremise 1)

/--
A rule set together with checked levels for its predicate dependencies.
-/
structure StratifiedProgram where
  private mk ::
  rules : List Rule
  private levels : Std.HashMap String Nat

def StratifiedProgram.empty : StratifiedProgram := ⟨[], {}⟩

def StratifiedProgram.level (program : StratifiedProgram) (relation :
    String) : Nat :=
  program.levels[relation]?.getD 0

/-!
Start every vertex at level zero and use longest-path relaxation. To
relax an edge, add its weight to the premise's previous level and raise
the head's level if the sum is larger. After `k` rounds, a vertex's
level is the maximum weight of a walk of at most `k` edges ending there.
Each round reads from the previous levels while accumulating the maximum
for each head. Any valid levels must respect every edge along such a
walk, so its weight is a lower bound on the endpoint's level. Once
the computed levels satisfy all edges, they are therefore the least
valid levels.

If every cycle has weight zero, removing cycles from any walk preserves
its weight and leaves a path of at most `n - 1` edges in a graph with
`n` vertices. If an edge can still raise its head's level after `n - 1`
rounds, the graph therefore has a positive-weight cycle, which must go
through a negated premise. Summing the inequalities around that cycle
would require a vertex's level to be strictly above itself.

The code uses `n.pred` for the number of rounds, which gives zero rounds
for an empty graph.
-/

/--
Compute the least levels or reject a dependency cycle through negation.
-/
def stratify (rules : List Rule) : Except String StratifiedProgram := do
  let dependencies := rules.flatMap Rule.dependencies
  let predicates := (dependencies.flatMap fun dep => [dep.premise,
    dep.head]).eraseDups
  let required (levels : Std.HashMap String Nat) (dep : Dependency) :
    Nat :=
    levels[dep.premise]?.getD 0 + dep.gap
  let raise (levels : Std.HashMap String Nat) : Std.HashMap String Nat
    :=
    -- Read from the previous round's levels and accumulate head maxima
    -- in next.
    dependencies.foldl (init := levels) fun next dep =>
      let level := max (next[dep.head]?.getD 0) (required levels dep)
      next.insert dep.head level
  -- Nat.pred gives zero rounds for an empty graph.
  let levels := Nat.repeat raise predicates.length.pred {}
  if dependencies.any (fun dep => required levels dep >
    levels[dep.head]?.getD 0) then
    throw
      ("program is not stratified: " ++
        "a dependency cycle goes through negation")
  return ⟨rules, levels⟩

end LogicDsl.D2
