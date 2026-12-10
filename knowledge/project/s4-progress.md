---
type: Project Reference
title: "Positive and Stratified Datalog"
description: "Records the reviewed Datalog chapter, evaluated examples, design choices, and proof coverage."
tags: ["datalog", "d1", "d2", "tutorial"]
timestamp: 2026-12-10T00:00:00Z
---

# Positive and stratified Datalog

**The S4 implementation pass is complete.** D1 adds positive universally
quantified rules to the relational facts vocabulary and repeatedly derives
consequences to a least fixed point over a finite program domain. D2 adds
stratified negation, which checks absence only after the referenced relation
is complete. The [Datalog theory article](../theory/datalog.md) develops the
semantic ideas.

## Chapter 4 writing review

The chapter starts from what a Q1 assignment establishes, then introduces
a positive rule as a way to derive a fact under that assignment. The
reachability example follows three productive rounds before explaining
termination and leastness. A separate nullary example distinguishes
matching premises from completing a binder over the program domain.

The second part introduces stratified negation through the need to finish
a relation before drawing a conclusion from absence. The destination
example connects the sign of each dependency with the evaluator's two
fact sets and the five then two answers at successive requests.

Independent first-reader review covered both parts in module order.
Revisions clarified the domain of inherited Q1 checks, the role of the
head-tuple bound, and how head relations determine rule levels. The
eleven modules retain the executable declarations, proofs, and examples
of the writing baseline `f57e35d` in their original book order.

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
variable scope. Q1's `q1Formula` uses this atom with grouping, conjunction,
and existential binding. It has one recursive `elabFormula` that builds the
grouped Formula tree. D1 uses `q1Atom` for its conclusion and a flat sequence
of `q1Atom`s for its body; elaboration maps the shared `elabAtom` over that
sequence to make the ordered premise list already used by its evaluator. D2
uses a flat sequence of positive or negated `q1Atom` literals, then partitions
them into positive and negative premises. Neither Datalog grammar adds a
second conjunction tree or accepts existential rule bodies.

D1's evaluator keeps its positive-rule operations together: premise matching,
assignment completion, grounding, positive consequence generation, and
materialization. D2 imports that module and composes the smaller
matching and grounding operations with its own negative-premise test and
stratum closure. D1's consequence operation remains positive-only; D2 owns its
negation behavior.

- Rule variables are introduced by an optional `∀` prefix. Identifiers in
  scope elaborate to variables, quoted strings are constants, and an
  identifier outside the scope is rejected. Variables not written in the
  prefix are therefore not implicit rule variables. Every bound variable
  ranges over the fixed program domain:
  names in the facts and in all rules visible at that request. Thus positive
  premises narrow the assignments but do not determine the full range.
- D1 bodies are nonempty flat lists of positive atoms joined by `∧`, followed
  by one positive head. Grouping parentheses and existential binders are not
  part of the Datalog rule grammar. D1 computes transitive closure from base
  and recursive rules. Separately, D1 and D2 inherit Q1's closed-formula
  `#check` action and formula-defined relation action. A check evaluates its
  Q1 formula over the current rule closure; a named query evaluates a stored
  Q1 formula over the closure available at that query. Both actions are
  distinct from the Datalog rule grammar. `#query Name` reports tuple
  relations and formula-defined relations using their signature labels.
- D2 adds `¬` before a body atom. Variables in a head or negative premise
  need not occur in a positive premise; unbound values are enumerated from
  the program domain before the absence test. Its body is also a flat list,
  with no formula grouping.
- For each rule, a body-to-head dependency is weak for a positive premise and
  strict for a negative one. D2 relaxes the resulting level constraints and
  rejects the program if any remain violated, which detects direct and
  indirect cycles through negation. Each new rule is checked against the
  current program before it enters the document context.
- D1 joins positive premises against the facts known in the current round,
  extends the partial matches with values for remaining binders from the
  fixed program domain, and repeats until no tuples are added. Its Lean
  termination measure counts the complement of the finite program universe:
  relation/arity pairs from input facts and rule atoms, crossed with tuples
  over the fixed domain. This measure is proof-only and erased from the
  compiled loop. D2 still uses `headTupleBound` for its stratum loop. The
  domain includes constants from all rule atoms, even constants that occur
  only in a body.
- D2 evaluates levels in order. A negative relation is completed at a lower
  level before its absence is tested; same-level positive rules are closed
  together. Each request recomputes results from the facts and rules visible
  at that position in the document.

The grammar uses the shared `dsl { ... }` wrapper and semicolon-terminated
items. The Datalog rule grammar does not add disjunction, computed terms,
arithmetic, multiple rule heads, or sorted signatures. Q1 formula-defined
relations remain a separate inherited document action. Both D1 and D2 accept
closed Q1-formula checks and named queries, including formula-defined names.

## Verification and limits

On implementation revision `47cecbb`, the implementer ran
`lake --quiet build LogicDsl.Logics.Relational.D2 Book` and
`lake --quiet build`; both passed. Guarded document checks passed using direct,
aggregate, and reverse-order imports, alongside F0/Q1/Q1S compatibility. Those
checks exercised six `Reach` rows and three then zero `Allowed` rows with both
asserted and derived blockages, repeated-variable matching, nullary and ground
rules, two levels of negation, negation appearing before positive premises,
and diagnostics for unbound variables, unknown relations, arity errors,
duplicate binders, and negative dependency cycles.

Revision `93e39fe` removes the derived blockage from the D2 example; its
pre-commit hook passed OKF validation and the full Lean build, then regenerated
the Verso book. The revised example returns five and then two `Allowed` rows,
as recorded above.

Revision `789202b` removed the injected Q1 conjunction category. Q1 uses its
own formula tree; D1 and D2 parse flat premise lists that match their rule
representations. Focused Q1/D1/D2/Book builds and the default
`lake --quiet build` passed. Guarded documents checked Q1 grouping,
existential scope, shadowing, staffing answers and diagnostics; D1/D2 premise
order, outputs, parse rejection of empty, grouped, and existential bodies,
and direct, aggregate, reverse-order and earlier-language imports. The source
commit hook also passed OKF validation, rebuilt Lean, and generated the book.

Lean verifies termination of recursive syntax traversal using the existing
syntax-child size lemma. In D1/Evaluation.lean,
`materialize_isLeastClosed` proves that materialization contains the input,
is closed under every rule's one-step consequences, and is least among closed
fact sets containing the input. Its proof justifies termination using the
finite program universe and uses monotonicity of positive premise matching
for leastness. The theorem is stated against the implemented one-step rule
semantics over the fixed program domain.
D2's stratification check still has executable checks and an explanatory
argument, but no separate theorem for its agreement with a declarative
stratification semantics. The evaluator uses straightforward joins and
recomputes each request; efficient semi-naive evaluation and incremental
maintenance remain outside S4.

The S4 implementation pass is closed with this proof gap explicit. The
roadmap records formalization as follow-up work, not as an incomplete
implementation acceptance item. Two useful results would extend the present
coverage:

- **Stratification correctness:** prove that `stratify` succeeds exactly when
  the dependency graph has no cycle through a negated premise, and that its
  returned levels satisfy the positive and strict-negative constraints.
- **Per-stratum least closure:** for a fixed completed lower-stratum fact set,
  prove that `closeStratum` reaches the least extension closed under that
  stratum's rules, including that its fuel bound suffices. Then prove that
  `materialize` composes those closures in stratum order.

D2 should not be assigned a single global least-fixed-point theorem like D1:
negation makes the whole rule operator nonmonotone. Its natural result is the
ordered composition of least closures with lower strata held fixed.

## Finite-domain rule variables

The initial evaluator required every head and negative variable to occur in a
positive premise. That was a range-restriction choice, not a consequence of
universal quantification. The finite-domain revision removes that restriction.
Each request now fixes a universe from the constants in its asserted facts and
visible rules. Positive matching supplies some values; the evaluator
enumerates every remaining binder over that universe before building a head
or testing negation. D2 uses the same universe across all strata, including
constants mentioned only in later strata.

An empty universe gives a quantified rule no instances, while a ground rule
still has one empty assignment. The executable D1 example shows a head-only
variable producing no tuple before any name is present, then `a` after a fact
introduces that value. Focused checks also covered head-only Cartesian
enumeration, negative-only variables, rule constants that add domain values,
ground and quantified nullary rules, and the existing five-then-two `Allowed`
results. The focused D1/D2/Book and default Lean builds passed. Direct and
aggregate checks covered these cases; the current source revision records the
checked implementation.

## Deferred review: D1 proof complexity

The user remains suspicious that the proof of `materialize_isLeastClosed` is
too complex for this small language and has chosen to move on from this review
for now. This is an open concern, not an accepted claim that the current proof
is necessary or optimal.

The leading suspected contributor is the implementation-level support
argument: the proof follows list-based premise joins, assignment-map updates,
completion of binders not assigned by positive premises, and grounding to
show every derived fact stays in the finite program universe. Allowing
unmatched binders adds a domain-support obligation because `completeAssignment`
enumerates their values. The `HashSet` representation adds proof friction
around finite complements and cardinality because its API has no subset
relation, but that appears secondary to connecting matching and grounding to
the finite universe. Revisit these contributors in a later phase; the concern
does not block moving on from the current implementation phase.
