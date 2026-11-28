---
type: Project Reference
title: "Positive and Stratified Datalog"
description: "Records the implemented S4 Datalog contract, evaluated examples, design choices, and proof coverage."
tags: ["datalog", "d1", "d2", "tutorial"]
timestamp: 2026-11-28T00:00:00Z
---

# Positive and stratified Datalog

**The S4 implementation pass is complete.** D1 adds positive universally
quantified rules to the relational facts vocabulary and repeatedly derives
consequences to a least fixed point. D2 adds safe, stratified negation, which
checks absence only after the referenced relation is complete. The semantic
ideas are developed in the [Datalog theory article](../theory/datalog.md).

## The chapter's program

```lean
dsl {
  def Edge(src, dst);
  def Reach(src, dst);
  def Blocked(node);
  def Allowed(src, dst);
  Edge("a", "b");
  Edge("b", "c");
  Edge("c", "d");
  Blocked("b");
  ∀ x y, Edge(x, y) → Reach(x, y);
  ∀ x y z, Edge(x, y) ∧ Reach(y, z) → Reach(x, z);
  ∀ x z, Reach(x, z) ∧ ¬Blocked(z) → Allowed(x, z);
  #query Reach;
  #query Allowed;
  Blocked("d");
  #query Allowed;
}
```

The D1 reachability closure is
`[{src: "a", dst: "b"}, {src: "a", dst: "c"}, {src: "a", dst: "d"},
{src: "b", dst: "c"}, {src: "b", dst: "d"}, {src: "c", dst: "d"}]`.
With `Blocked("b")` asserted, the D2 query returns
`[{src: "a", dst: "c"}, {src: "a", dst: "d"}, {src: "b", dst: "c"},
{src: "b", dst: "d"}, {src: "c", dst: "d"}]`. After `Blocked("d")` is
added, it returns `[{src: "a", dst: "c"}, {src: "b", dst: "c"}]`.

## Implementation and choices

The [D1 entry point](../../LogicDsl/Logics/Relational/D1.lean) and
[D2 entry point](../../LogicDsl/Logics/Relational/D2.lean) each import their
abstract syntax, grammar, elaboration, evaluation and document modules. The
Verso book includes the modules in that order under positive rules and
stratified negation. D1 reuses F0 signatures and facts and Q1 atoms, terms,
assignments, and answer formatting. Q1 owns the public `q1Atom` category and
the `elabAtom` helper, which checks the declaration signature, arity, and
variable scope. Its `q1Conjunction` category is the binder-free atom and
conjunction subset. The single `elabConjunction` walk builds the existing Q1
`Formula` tree and preserves grouping; `q1Formula` reuses it and adds
existential binding. D1 consumes `q1Atom` for its head and
`q1Conjunction` for its positive body, then uses `Formula.toConjuncts?` to
lower that tree to an ordered premise list. The lowering returns `none` for
existential formulas, which D1 syntax already excludes. D2 consumes `q1Atom`
on positive and negative premises while retaining its own signed-body grammar.

- Rule variables are introduced by an optional `∀` prefix. Identifiers in
  scope elaborate to variables; other identifiers and quoted strings are
  constants. Variables not written in the prefix are therefore not implicit
  rule variables.
- D1 bodies contain positive atoms joined by `∧`, may be parenthesized, and
  have one positive head. D1 computes transitive closure from base and
  recursive rules. Its `#check` handles ground atoms and its `#query Name`
  reports the named relation's tuples with signature labels.
- D2 adds `¬` before a body atom. Every variable used in the head or a
  negative premise must occur in a positive premise. Unused explicit binders
  are allowed. The positive occurrence supplies a value before the absence
  test runs.
- For each rule, a body-to-head dependency is weak for a positive premise and
  strict for a negative one. D2 relaxes the resulting level constraints and
  rejects the program if any remain violated, which detects direct and
  indirect cycles through negation. Each new rule is checked against the
  current program before it enters the document context.
- D1 joins positive premises against the facts known in the current round and
  repeats until no tuples are added. The round bound is the sum, over rule
  heads, of the candidate domain size raised to the head arity. The candidate
  values come from the asserted facts and constants in rule heads; positive
  matching supplies values for head variables.
- D2 evaluates levels in order. A negative relation is completed at a lower
  level before its absence is tested; same-level positive rules are closed
  together. Each request recomputes results from the facts and rules visible
  at that position in the document.

The grammar uses the shared `dsl { ... }` wrapper and semicolon-terminated
items. The language intentionally does not add disjunction, computed terms,
arithmetic, multiple heads, relation-valued definitions, or sorted signatures.
Both D1 and D2 accept ground-atom checks and named queries; the surface
specification now states that `#check` subset explicitly.

## Verification and limits

On implementation revision `47cecbb`, the implementer ran
`lake --quiet build LogicDsl.Logics.Relational.D2 Book` and
`lake --quiet build`; both passed. Guarded document checks passed using direct,
aggregate, and reverse-order imports, alongside F0/Q1/Q1S compatibility. Those
checks exercised six `Reach` rows and three then zero `Allowed` rows with both
asserted and derived blockages, repeated-variable matching, nullary and ground
rules, two levels of negation, negation appearing before positive premises,
and diagnostics for unsafe variables, unknown relations, arity errors,
duplicate binders, and negative dependency cycles.

Revision `93e39fe` removes the derived blockage from the D2 example; its
pre-commit hook passed OKF validation and the full Lean build, then regenerated
the Verso book. The revised example returns five and then two `Allowed` rows,
as recorded above.

Revision `23d99bb` extracted the Q1 atom and binder-free conjunction syntax for
reuse in D1 and D2. Revision `9f94ee1` made Q1's conjunction elaborator the
single typed syntax walk and added the explicit Formula-to-premises lowering
for D1. Focused Q1/D1/D2/Book builds and the default `lake --quiet build`
passed. Guarded documents checked Q1 grouping, existential scope, shadowing,
staffing answers and diagnostics; D1 atom order, D1/D2 outputs and parse
rejection of existential D1 bodies; and direct, aggregate, reverse-order and
earlier-language imports. The source commit hook also passed OKF validation,
rebuilt Lean, and generated the book.

Lean verifies termination of recursive syntax traversal using the existing
syntax-child size lemma. The finite closure bound and stratification test have
executable checks and explanatory arguments, but no separate theorem proves
that their results coincide with an independently defined Datalog semantics.
The evaluator uses straightforward joins and recomputes each request; efficient
semi-naive evaluation and incremental maintenance remain outside S4.
