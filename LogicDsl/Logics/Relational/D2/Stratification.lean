import LogicDsl.Logics.Relational.D2.AbstractSyntax
import Std.Data.HashMap.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
D1 can close all its positive rules together. D2 uses stratification because
a negated premise tests for absence and must wait until the referenced
relation is complete.

A stratum is a level assigned to a relation. Each premise gives a dependency
edge from its relation to the rule's head relation. The gap on that edge is
`0` for a positive premise and `1` for a negated premise. The head's level
must be at least the premise's level plus the gap.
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

/-- A rule set together with checked levels for its predicate dependencies. -/
structure StratifiedProgram where
  private mk ::
  rules : List Rule
  private levels : Std.HashMap String Nat

def StratifiedProgram.empty : StratifiedProgram := ⟨[], {}⟩

def StratifiedProgram.level (program : StratifiedProgram) (relation : String) : Nat :=
  program.levels[relation]?.getD 0

/-!
Start every relation at level zero. Each round calculates the required levels
from the previous round's premise levels. Each head keeps the maximum of its
previous level and the levels its incoming edges require. After `k` rounds,
a relation's level is the greatest sum of gaps along a sequence of at most
`k` consecutive edges ending at that relation.

Without a cycle through negation, every cycle has total gap zero. Removing
cycles from a sequence preserves its total gap and leaves at most `n - 1`
edges, where `n` is the number of relations in the dependency graph. All
lower bounds would then have propagated after `n - 1` rounds, so a remaining
violated inequality implies a cycle through negation. Along such a cycle,
the inequalities would require a relation to be strictly above itself.
An empty dependency graph needs zero rounds.
-/

/-- Compute the least levels or reject a dependency cycle through negation. -/
def stratify (rules : List Rule) : Except String StratifiedProgram := do
  -- Combine the dependency edges from all rules into one list.
  let dependencies := rules.flatMap Rule.dependencies
  -- Collect the distinct relation names at both ends of the edges for the round bound.
  let predicates := (dependencies.flatMap fun dep => [dep.premise, dep.head]).eraseDups
  -- The minimum head level is the premise's level plus the gap. A missing
  -- premise level defaults to zero.
  let required (levels : Std.HashMap String Nat) (dep : Dependency) : Nat :=
    levels[dep.premise]?.getD 0 + dep.gap
  -- Read requirements from the previous round's `levels`, so each bound
  -- travels one edge per round. In `next`, keep each head's previous level
  -- or the largest requirement seen so far, whichever is higher.
  let raise (levels : Std.HashMap String Nat) : Std.HashMap String Nat :=
    dependencies.foldl (init := levels) fun next dep =>
      let level := max (next[dep.head]?.getD 0) (required levels dep)
      next.insert dep.head level
  -- Start with an empty map, representing level zero everywhere. Run one
  -- fewer round than there are relations, with zero rounds for an empty graph.
  let levels := Nat.repeat raise predicates.length.pred {}
  -- After these rounds, an edge that still requires a higher head level
  -- signals a cycle through negation.
  if dependencies.any (fun dep => required levels dep > levels[dep.head]?.getD 0) then
    throw "program is not stratified: a dependency cycle goes through negation"
  -- The levels satisfy every inequality. Package them with the original rules.
  return ⟨rules, levels⟩

end LogicDsl.D2
