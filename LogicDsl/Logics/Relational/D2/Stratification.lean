import LogicDsl.Logics.Relational.D2.AbstractSyntax
import Std.Data.HashMap.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
D1 can close all its positive rules together. D2 uses stratification because
a negated premise tests for absence and must wait until the referenced
relation is complete.

A stratum is a level assigned to a relation. The head has to be at or
above each positive premise's level and strictly above each negated
premise's level. We can satisfy these inequalities exactly when no
dependency cycle contains a negative edge.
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
Start every relation at level zero. Each round propagates the lower
bounds along one dependency edge. With no negative cycle, removing a
cycle of positive edges leaves the same required level, so a path with
at most one fewer edge than there are predicates suffices. After that
many rounds, a violated inequality indicates a negative cycle.
-/

/-- Compute the least levels or reject a dependency cycle through negation. -/
def stratify (rules : List Rule) : Except String StratifiedProgram := do
  let dependencies := rules.flatMap Rule.dependencies
  let predicates := (dependencies.flatMap fun dep => [dep.premise, dep.head]).eraseDups
  let required (levels : Std.HashMap String Nat) (dep : Dependency) : Nat :=
    levels[dep.premise]?.getD 0 + dep.gap
  let raise (levels : Std.HashMap String Nat) : Std.HashMap String Nat :=
    dependencies.foldl (init := levels) fun next dep =>
      let level := max (next[dep.head]?.getD 0) (required levels dep)
      next.insert dep.head level
  let levels := Nat.repeat raise predicates.length.pred {}
  if dependencies.any (fun dep => required levels dep > levels[dep.head]?.getD 0) then
    throw "program is not stratified: a dependency cycle goes through negation"
  return ⟨rules, levels⟩

end LogicDsl.D2
