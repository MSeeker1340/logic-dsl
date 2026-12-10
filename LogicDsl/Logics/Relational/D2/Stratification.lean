import LogicDsl.Logics.Relational.D2.AbstractSyntax
import Std.Data.HashMap.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
D1 can close all its positive rules together. D2 uses stratification
because a negated premise tests for absence and must wait until the
referenced relation is complete.

The dependency graph has a directed edge from each premise relation to
its rule's head relation. A positive premise gives an edge of weight
`0`, and a negated premise gives an edge of weight `1`. A stratum is a
relation's level. Along each edge, the head's level must be at least the
premise's level plus the edge weight.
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
for each head.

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
