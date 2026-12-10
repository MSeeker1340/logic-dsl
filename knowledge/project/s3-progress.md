---
type: Project Reference
title: "Many-sorted Facts and Queries"
description: "Records the reviewed Q1S chapter, sort checking, sorted active domains, and executable examples."
tags: ["q1s", "many-sorted-logic", "tutorial"]
timestamp: 2026-12-10T00:00:00Z
---

# Many-sorted facts and queries

**The S3 implementation pass is complete.** Q1S extends the Q1 conjunctive-query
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

It returns `[{person: "alice", org: "lab", country: "nz"}]`. Using one variable in
the worker and country positions, as in `Works(x, o) ∧ Located(o, x)`, reports
that `x` has sort `Person` where `Country` is required.

## Implementation and choices

The [Q1S entry point](../../LogicDsl/Logics/Relational/Q1S.lean) imports five
teaching modules in book order: abstract syntax, grammar, elaboration,
evaluation and documents. The [document module](../../LogicDsl/Logics/Relational/Q1S/Document.lean)
contains the executable program and sorted active-domain checks. It also
includes the ill-sorted join as a commented example with its diagnostic noted.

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

## Sort constraints during elaboration

Earlier fragments also use syntax-directed elaboration and a context. F0
looks up relation signatures and checks arity; Q1 additionally tracks variable
scope. Q1S adds sort constraints to that process.

For each atom, its relation signature supplies the expected sort at every
argument position. Elaboration passes that known sort down to the term. A
bound variable's first occurrence records it; later occurrences must agree.
For `Works(x, o) ∧ Located(o, x)`, the first atom gives `x` sort `Person` and
`o` sort `Organization`. The second confirms `o` and rejects `x` because the
position requires `Country`. Conjunction passes updated bindings from left to
right. An unconstrained binder needs an annotation because no occurrence
supplies its sort.

This is a small, syntax-directed form of type inference and unification:
Q1S compares named sorts for equality and fills missing variable sorts. It is
not a general unification algorithm. The broader design lesson applies to
typed DSLs: a context records known information, elaboration checks uses and
can accumulate constraints. Languages with compound or polymorphic types,
overloading, or order-independent inference may need richer constraints and a
general solver. The particular inference strategy depends on the language.

## December writing review

The chapter motivates sorted signatures as a way to check which kinds of
objects a relation position can accept before evaluating a formula. It
explains how a positional requirement determines an unannotated variable’s
sort, then traces a shared organization and a conflicting person–country
binding. The worked document uses the staffing query and the empty Country
domain to distinguish the sort of a declared name from its availability
as an active-domain candidate.

The outline and five sections received independent first-reader review.
The reviews prompted earlier explanations of declaration order, optional
annotations, and the scope that survives an existential. The Lean
implementation and executable examples match `88d59e0`.

The HTML uses the same tutorial rendering as Chapters 1 and 2. It
opens each section with its prose, omits source setup commands, and
places the seven Lean results below their examples.

## Verification and limits

The document checks that `WorkLocations` produces the tuple above; the
Q1-style staffing query returns Alice, then Alice and Bob after Bob's fact is
inserted; and a closed employment check is true. It also checks that a
Country-only output has no answers when no Country name occurs in facts, and
that an annotated Country existential is false over that empty active domain.
When enabled during implementation, the bad join produced the expected sort
diagnostic at the conflicting `x`.
Q1S assumes well-sorted records from elaboration; no separate soundness theorem
for the sort checker has been proved. No unresolved implementation choice
blocks the S3 contract.

`lake --quiet build` and the repository pre-commit hook passed. The hook
validated OKF, built Lean and regenerated the book. Import checks passed with
the aggregate `LogicDsl` import and with direct F0/Q1S imports in both orders.
The only proof obligation specific to this implementation is structural
recursion termination via the existing syntax-child size lemma.
