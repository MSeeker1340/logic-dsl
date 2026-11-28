---
type: Theory Article
title: "Positive and Stratified Datalog"
description: "Explains recursive rule closure over finite relations and absence tests evaluated by dependency strata."
tags: ["datalog", "fixed-points", "recursion", "negation"]
timestamp: 2026-11-28T00:00:00Z
---

# Positive and stratified Datalog

Facts describe an input instance. A rule says which further tuples follow
whenever a conjunction of tuples is already known. Recursion lets a rule use
the relation it defines, so the consequences must be computed until no new
tuple can be added. The project introduces these ideas in [D1 and D2](../project/s4-progress.md)
using a finite relational vocabulary and function-free rules. Soufflé's
[transitive-closure tutorial](https://souffle-lang.github.io/tutorial) gives a
concrete Datalog example of the same recursive pattern.

## Rules and positive closure

A positive rule has the form

```text
∀ x₁ … xₙ, B₁ ∧ … ∧ Bₖ → H
```

where the `Bᵢ` and `H` are relation atoms. The variables are universally
quantified: every assignment that makes every premise true supplies a
conclusion. A rule whose premises use only input relations is a base rule; a
rule whose premises include a recursively defined relation can extend the
result in later rounds.

Let `I` be a set of ground facts. One consequence step retains every fact in
`I` and adds each ground head whose premises are all in `I`. Write this
inflationary operation as `T(I)`. It is monotone: if `I ⊆ J`, every positive
premise true in `I` is also true in `J`, so `T(I) ⊆ T(J)`. Starting from the
asserted facts gives the ascending sequence

```text
I₀ = input facts
Iₙ₊₁ = T(Iₙ)
```

With a finite domain and no constructors that create new values, only finitely
many ground tuples can occur. Therefore this sequence eventually stops growing.
Its stable result is a fixed point of `T`. It is the *least* closed result
containing the input: any set that contains the input and is closed under the
rules contains each round by induction, and therefore contains the stable
result. This gives recursive rules a declarative meaning independent of how
many rounds an implementation needs.

For a directed graph, use the rules

```text
∀ x y,   Edge(x, y) → Reach(x, y)
∀ x y z, Edge(x, y) ∧ Reach(y, z) → Reach(x, z)
```

The first rule inserts every edge into `Reach`. The second composes an edge
with a path already found. For input edges `a → b`, `b → c`, and `c → d`, the
closure contains `(a,b)`, `(a,c)`, `(a,d)`, `(b,c)`, `(b,d)`, and `(c,d)`.
It does not contain `(x,x)` unless the input and rules derive such a pair.

To keep this computation finite, the S4 rule language admits relation atoms,
conjunction, one head atom, and constants or variables as arguments. It adds no
function symbols, arithmetic, disjunction, or rule constructors. Each rule's
head and negative variables must occur in a positive premise; that premise
provides a value for them from a finite relation. This is the range-restriction
condition used by the implementation. It is a small, explicit contract rather
than a claim that all Datalog systems use exactly these rules. Soufflé also
supports extensions such as arithmetic, which can permit nonterminating
programs ([tutorial](https://souffle-lang.github.io/tutorial#introduction-to-datalog)).

## Negation and strata

For a positive rule, adding facts cannot invalidate a conclusion already
derived. Negation changes that behavior: `¬Blocked(x)` means that no matching
`Blocked` tuple is present. If the `Blocked` relation is still growing, a
currently absent tuple may appear in a later round. So a negated premise must
wait until its relation is complete.

Construct a dependency graph with an edge from each body relation to the rule's
head relation. Mark an edge negative when that premise is negated. Assign each
relation a nonnegative stratum such that the head of a positive dependency is
at the same or a higher stratum than its body relation, and the head of a
negative dependency is strictly higher. Such levels exist exactly when there
is no dependency cycle containing a negative edge. This is the stratification
condition; Soufflé's language
documentation also describes stratified negation by excluding cycles through
negation ([Datalog language](https://souffle-lang.org/datalog-language)).

Evaluation first completes the lower strata. It then holds their relations
fixed while closing the current stratum under its positive rules. A negated
premise tests absence in one of those completed lower relations. This makes
negation a closed-world test relative to the chosen finite input and derived
relations; it is not a claim that an absent fact is false in every possible
model.

For the S4 example, the graph has the edges `a → b → c → d`. The positive
rules derive `Reach`; another rule derives `Blocked("c")` when a path ends at
`c`, in addition to the asserted `Blocked("b")`. The `Allowed` rule is

```text
∀ x z, Reach(x, z) ∧ ¬Blocked(z) → Allowed(x, z)
```

`Allowed` depends negatively on `Blocked`, so `Blocked` is completed first.
The unblocked endpoint `d` then yields `(a,d)`, `(b,d)`, and `(c,d)`. After
asserting `Blocked("d")`, the next request returns no `Allowed` tuples.

Range restriction and stratification address separate problems. Range
restriction ensures a positive body supplies every value needed by a head or
negative premise. Stratification ensures a negative test reads a completed
relation. Passing one check does not imply the other.

## Scope of the implementation

The [S4 implementation](../project/s4-progress.md) recomputes each request
from the facts and rules visible at that document position. D1 joins positive
premises against the current fact set and repeats saturation up to a finite
bound based on the candidate tuples for rule heads. D2 relaxes dependency-level
constraints, rejects a remaining violated constraint, then evaluates strata
in order. The checker supports ground-atom `#check`; `#query Name` reports all
tuples of the named relation in signature order.

Lean verifies termination of recursive syntax traversals. The fixed-point
bound and stratification algorithm have executable checks and explanatory
arguments, but this increment does not prove separate semantic-correctness
theorems for those evaluators. The intentionally direct joins and repeated
saturation favor an inspectable first implementation over a production
evaluation strategy.
