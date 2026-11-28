---
type: Project Reference
title: "Many-sorted Facts and Queries"
description: "Records the completed S3 Q1S implementation, its surface choices, executable examples, and checked behavior."
tags: ["q1s", "many-sorted-logic", "tutorial"]
timestamp: 2026-11-28T00:00:00Z
---

# Many-sorted facts and queries

**S3 is complete.** The Q1S implementation extends the Q1 conjunctive-query
language with sorts on relation arguments and variable assignments. The
[specification](./surface-language-specification.md#q1s) motivates this with
employment and location relations: a join can share an organization variable,
while sharing a person variable with a country position is ill-sorted.

## The chapter's program

```lean
dsl {
  def Person : Sort;
  def Organization : Sort;
  def Country : Sort;
  def alice : Person;
  def lab : Organization;
  def nz : Country;
  def Works(person: Person, org: Organization);
  def Located(org: Organization, country: Country);
  Works(alice, lab);
  Located(lab, nz);
  def WorkLocations(person, org, country) := Works(person, org) ∧ Located(org, country);
  #query WorkLocations;
}
```

It returns `[{person: "alice", org: "lab", country: "nz"}]`. Replacing the
shared organization with `x` in `Works(x, o) ∧ Located(o, x)` reports that
`x` has sort `Person` where `Country` is required.

## Implementation and choices

The [Q1S entry point](../../LogicDsl/Logics/Relational/Q1S.lean) imports five
teaching modules in book order: abstract syntax, grammar, elaboration,
evaluation and documents. The [document module](../../LogicDsl/Logics/Relational/Q1S/Document.lean)
contains the full executable program, incompatibility diagnostic, and sorted
active-domain checks.

- `def Person : Sort;` declares a sort; `def alice : Person;` declares a
  constant. Constants and variables are identifiers in atoms; a name in
  variable scope refers to the variable, while a declared constant outside
  that scope refers to the object. A constant name has one sort throughout
  the document.
- Base relation signatures annotate each argument, for example
  `Works(person: Person, org: Organization)`. Definitions retain that signature
  together with their formula body.
- Definition headers and existential binders infer sorts from uses. An
  annotation is available when a variable has no constraining occurrence;
  otherwise elaboration reports that it cannot infer the sort.
- Elaboration threads variable constraints through conjunctions. Reusing a
  variable at a position with a different sort is an error. Existentials may
  shadow outer variables, and their constraints do not leak out of scope.
- Constants and variables are checked against the expected argument sort.
  Formula assignments range over names of that sort that occur in visible
  facts. Thus a declared sort with no fact names has an empty active domain.

## Verification and limits

The document checks that `WorkLocations` produces the tuple above; the
Q1-style staffing query returns Alice, then Alice and Bob after Bob's fact is
inserted; and a closed employment check is true. It also checks that a
Country-only output has no answers when no Country name occurs in facts, and
that an annotated Country existential is false over that empty active domain.
The bad join produces the expected sort diagnostic at the conflicting `x`.

`lake --quiet build` and the repository pre-commit hook passed. The hook
validated OKF, built Lean and regenerated the book. Import checks passed with
the aggregate `LogicDsl` import and with direct F0/Q1S imports in both orders.
The only proof obligation specific to this implementation is structural
recursion termination via the existing syntax-child size lemma. The evaluator
assumes well-sorted records from elaboration; no separate soundness theorem
for the sort checker has been proved. No unresolved implementation choice
blocks the S3 contract.
