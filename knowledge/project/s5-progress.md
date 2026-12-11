---
type: Project Reference
title: "Horn Programming"
description: "Records the implemented S5 P1 contract, worked proof search, design choices, and verification limits."
tags: ["horn", "prolog", "p1", "tutorial"]
timestamp: 2026-12-11T00:00:00Z
---

# Horn programming

**The S5 implementation pass is complete.** P1 adds finite constructor terms,
occurs-check unification, and definite Horn search. Predicate and constructor
declarations use explicit `: Predicate` and `: Constructor` annotations,
following Q1S's typed declaration pattern. Its source starts from the
[P1 entry point](../../LogicDsl/Logics/Relational/P1.lean); the
[surface contract](./surface-language-specification.md#p1) gives the notation.

## Writing readiness and review

The implementation review deferred writing until the account of unification
could be rewritten. Chapter 5 now follows one membership proof through that
calculation, beginning with the opening approved in the writing pass.

## Chapter 5 writing review

Each of the six P1 sections received independent first-reader review. The
revised unification section works out why binding the list head to Alice
also determines the earlier query variable. It then explains how the occurs
check excludes a finite tree containing itself and how each solver step
decreases one component of the termination measure. The search and document
sections connect the clause paths to the visited states and the status line
after the three-visit query.

The writing comparison used revision `0c4690c`, which includes the checked
implementation and the current listing format. All six module bodies match
that baseline after removing narrative, and the book includes them in the
same order. The verification limits below still apply.

## The chapter's program

```lean
dsl {
  def Member(element, list) : Predicate;
  def cons(head, tail) : Constructor;
  def nil() : Constructor;
  ∀ x t, Member(x, cons(x, t));
  ∀ x y t, Member(x, t) → Member(x, cons(y, t));
  def Listed(element) : Predicate;
  ∀ x, Member(x, cons("alice", cons("bob", nil()))) → Listed(x);
  #query Listed;
}
```

The query displays `[{element: "alice"}, {element: "bob"}]`. Internally, each
answer also carries a clause path; `#query` does not print that path. Numbers
count only clauses (facts and rules), starting from one in source order;
declarations are not counted. Thus `[3, 1]` means use the third clause, the
`Listed` rule, then the first clause, the `Member` fact that matches the list
head. `[3, 2, 1]` means use the `Listed` rule, then the recursive `Member`
clause to skip `"alice"`, then the `Member` fact to match `"bob"`.

## Implementation and choices

The implementation is split into six literate modules under
`LogicDsl/Logics/Relational/P1/`: `AbstractSyntax`, `Grammar`, `Elaboration`,
`Unification`, `Search`, and `Document`. The public module is
`LogicDsl/Logics/Relational/P1.lean`; it is imported from `LogicDsl.lean` and
registered in `Book.lean` under **Horn programming**.

- `Term` distinguishes variables, string literals, and named constructor
  applications. A constructor declaration records its arity. `Atom` applies a
  predicate to an ordered list of terms. A clause has a head and zero or more
  premises; zero premises make it a fact.
- P1 follows Q1S's typed declaration pattern: `def Name(labels) : Predicate;`
  declares a predicate, and `def name(labels) : Constructor;` declares a
  constructor. The annotation selects the role independently of identifier
  spelling. Predicate labels supply query output names; constructor labels
  establish arity. One name cannot be declared under both roles.
- A `∀` prefix scopes variables over one clause; there are no document-global
  variables. Every variable used in a clause must appear in its prefix. Prefix
  variables may be unused: universal quantification over a variable absent
  from the clause is vacuous. A bare identifier in a term position is a
  variable; strings are literals and constructor applications build compound
  terms. Clause bodies are nonempty flat conjunctions; heads are single atoms.
- Unification applies the current substitution to each equation, then matches
  literals or decomposes same-name, same-arity constructors. Binding performs
  an occurs-check, so finite terms such as `x = cons(x, nil())` fail. There is
  no rational-tree interpretation.
- Search expands the leftmost goal and visits clause alternatives in source
  order, depth first. Each clause use receives a fresh variable scope. Each
  successful branch contributes an answer, including repeated substitutions
  from distinct proofs. Clause paths record applications in order.
- `#query Name;` searches for the named predicate. `#query Name for n;`
  limits visited search states (including states with no goals left), with a
  default budget of 1000. At the limit, answers already found are retained and
  the output says search is incomplete if branches remain. A query with no
  matching clauses returns an empty, complete result. Residual variables are
  printed as `_v0`, `_v1`, etc.; repeated occurrences of one residual variable
  share a generated name within that answer.
- Importing P1 alone supports `dsl { ... }`. In the aggregate import,
  `dsl p1 { ... }` explicitly selects P1 for documents that overlap older
  fragment grammars. The exact P1 example also resolves through P1's plain
  `dsl` syntax.

## Search and resource examples

The runnable document in `P1/Document.lean` requests `Listed` with budget 3
and prints Alice followed by an incomplete-search marker. Its internal trace
for Alice is `[3, 1]`. With the default budget it prints Alice and Bob in
depth-first proof order, with internal traces `[3, 1]` and `[3, 2, 1]`. A
temporary three-element list confirms the recursive clause can be freshly
reused: Carol's internal trace is `[3, 2, 2, 1]`.

Exact boundary checks found that budgets 0, 3, 5, and 6 yield respectively:
no answers/incomplete; Alice/incomplete; Alice and Bob/incomplete; and Alice
and Bob/complete. The `nil()` branch requires a final unsuccessful state
visit, which explains the last boundary.

## Verification and limits

The public example builds through the Lean and Verso project workflow. The
focused implementation checks and their exact revision are recorded in the
[project log](./log.md).

The semantics assumes finite syntax trees and free constructors. `elabTerm`
has a structural termination proof by syntax-tree size. The unifier's
recursive loop has a well-founded proof using the lexicographic measure
`(number of distinct variables in pending equations, sizeOf pending equations)`.
These proofs establish termination, not soundness or completeness of
unification or search. The full Prolog proof-search problem is undecidable;
P1's `visit` is a total, budget-bounded search that reports when answers may
be incomplete. P1 closed-goal `#check`, machine-checked unification/search
correctness properties, tabling, and fair search remain outside this
implementation pass.
