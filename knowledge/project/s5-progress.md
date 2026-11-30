---
type: Project Reference
title: "Horn Programming"
description: "Records the implemented S5 P1 contract, worked proof search, design choices, and verification limits."
tags: ["horn", "prolog", "p1", "tutorial"]
timestamp: 2026-11-29T00:00:00Z
---

# Horn programming

**The S5 implementation pass is complete, including its typed declaration
revision.** P1 adds finite constructor terms, occurs-check unification, and
definite Horn search. The initial implementation used capitalization to pick
declaration roles; this conflicted with the project's identifier conventions.
The checked working tree now uses explicit `: Predicate` and `: Constructor`
annotations, borrowing Q1S's typed declaration pattern. Its source starts
from the [P1 entry point](../../LogicDsl/Logics/Relational/P1.lean); the
[surface contract](./surface-language-specification.md#p1) gives the notation.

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

The answers are `[{element: "alice"}, {element: "bob"}]`. The corresponding
clause paths are `[6, 1]` and `[6, 2, 1]`: clause 6 calls `Member`, clause 1
proves the first list element, and clause 2 skips the head before clause 1
proves the second. Paths count facts and rules from one in source order.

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
  constructor. The annotation, not identifier case, selects the role.
  Predicate labels supply query output names; constructor labels establish
  arity. One name cannot be declared under both roles.
- A `∀` prefix scopes variables over one clause. Every variable occurrence
  must be bound there. A bare identifier in a term position is a variable;
  strings are literals and constructor applications build compound terms.
  Clause bodies are nonempty flat conjunctions; heads are single atoms.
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
and obtains Alice with `[6, 1]`, marked incomplete. With the default budget it
obtains Alice and Bob in depth-first proof order. A temporary three-element
list confirms the recursive clause can be freshly reused: Carol is supported
by `[6, 2, 2, 1]`.

Exact boundary checks found that budgets 0, 3, 5, and 6 yield respectively:
no answers/incomplete; Alice/incomplete; Alice and Bob/incomplete; and Alice
and Bob/complete. The `nil()` branch requires a final unsuccessful state
visit, which explains the last boundary.

## Verification and limits

The typed declaration revision is a working-tree change based on
implementation revision `446cf2e`. It passed `lake --quiet build` and
`lake --quiet build LogicDsl.Logics.Relational.P1 Book`. Temporary focused
`lake env lean` documents checked direct and aggregate imports, syntax
selection, same and mixed capitalization, declaration-role and scope
diagnostics, query outputs, residual variable sharing, occurs-check rejection,
body order, recursive freshness, proof paths, and budget boundaries. Checks
also confirmed missing or unknown annotations and cross-kind duplicate names
are rejected, while older F0/Q1S forms remain available in aggregate imports.

The earlier `446cf2e` commit hook passed OKF validation, a full Lean build, and
book generation for the original declaration spelling. The typed revision has
not yet run the commit hook or generated-book check and is not committed; an
escalated commit was rejected by automatic approval review pending explicit
user approval.

The verification above applies to revision `446cf2e` and its initial,
capitalization-based declaration syntax. It does not verify the typed syntax
update currently in progress. The semantics assumes finite syntax trees and free constructors. These are
executable behavioral checks, not a proof of soundness or completeness of
unification or search. `unify` is currently a `partial def`; a termination
argument by variable elimination and equation-size decrease remains informal.
P1 closed-goal `#check`, machine-checked unification/search properties,
tabling, and fair search remain outside this implementation pass.
