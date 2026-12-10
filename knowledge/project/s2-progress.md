---
type: Project Reference
title: "Conjunctive Queries"
description: "Records the completed S2 chapter, its query contract, executable results, and scope law."
tags: ["q1", "conjunctive-queries", "tutorial"]
timestamp: 2026-12-10T01:31:25Z
---

# Conjunctive queries

**S2 is complete.** All six sections are included in the [Verso book](../../Book.lean).
S1 checks whether a ground atom has been asserted. S2 introduces
formulas for conditions that combine several atoms and bind a variable
across them. The running example is the
[relation definition in the surface specification](./surface-language-specification.md#facts-and-conjunctive-queries).
The [Q1 library entry point](../../LogicDsl/Logics/Relational/Q1.lean)
lists the six executable teaching modules in book order.
The [theory of conjunctive queries](../theory/conjunctive-queries.md)
gives the satisfaction clauses and the condition for moving an
existential binder.

## The chapter's final program

```lean
dsl {
  def Works(person, org);
  def Located(org, country);
  Works("alice", "lab");
  Works("ben", "clinic");
  Located("lab", "nz");
  def StaffInNewZealand(person) :=
    ∃ org, Works(person, org) ∧ Located(org, "nz");
  #query StaffInNewZealand; -- [{person: "alice"}]
  #check ∃ person, Works(person, "lab"); -- true
  Works("bob", "lab");
  #query StaffInNewZealand; -- [{person: "alice"}, {person: "bob"}]
}
```

Alice's employment and location facts agree on `"lab"`. Ben works at the
clinic, which has no recorded New Zealand location. Bob qualifies once his
employment fact is visible. The query reports their names in the `person`
field and keeps the matching organization local to its formula.

The [executable document](../../LogicDsl/Logics/Relational/Q1/Document.lean)
reports the answers shown above.

## Published chapter

### 1. From ground atoms to formulas — `AbstractSyntax.lean`

The staffing query combines two atoms with a shared workplace. The formula
tree distinguishes constants from variables and records where a binder takes
scope. Before binding `org`, the free occurrences are
`["person", "org", "org"]`. Binding it leaves `["person"]`. A nested
quantifier illustrates how an inner binding can shadow an outer one.

### 2. Writing terms and formulas — `Grammar.lean`

The grammar accepts both `∃ org, Works(person, org) ∧ Located(org, "nz")`
and the variant with parentheses around the existential and its first atom.
The two parses give the binder different scopes. A missing comma after the
bound name or a missing operand after `∧` prevents parsing. Q1 now gives atom
syntax its own `q1Atom` category. Its `q1Formula` grammar uses that atom with
grouping, conjunction, and existential binding. D1 and D2 reuse `q1Atom`,
while their flat rule bodies match the premise-list shape of Datalog rules.

### 3. Elaborating terms and formulas — `Elaboration.lean`

Elaboration uses F0's relation signatures and a list of names in scope.
With `person` supplied, the first parse elaborates to the staffing tree.
The narrower binder leaves `org` unbound in `Located`. A separate example
reports an arity error for `Works(person)`.
The single `elabFormula` traversal handles atoms, conjunction, grouping, and
existential binding, delegating atom checks to `elabAtom`. D1 and D2 reuse that
atom syntax and helper, while parsing their premise lists separately from Q1's
quantified formula grammar.

### 4. Finding witnesses and answers — `Evaluation.lean`

An assignment supplies object names for variables. The evaluator checks
ground tuples against the visible facts, uses the same assignment on both
sides of a conjunction, and tries active-domain values for an existential.
In the two-workplace example, both workplaces witness the staffing formula
for Alice. Projecting onto `person` returns the single tuple `["alice"]`.

### 5. Defining and querying relations — `Document.lean`

A definition's signature labels bring its output parameters into scope.
The document stores the elaborated body under the relation's name and
evaluates it against the facts visible at each request. The
[final program](#the-chapters-final-program) shows how adding Bob's fact
changes the answer to the same named query.

### 6. When can a binder move? — `Laws.lean`

`Formula.move_exists` proves that `(∃ x, A) ∧ B` and `∃ x, (A ∧ B)`
have the same truth value for every fact set, domain and assignment when
`x` has no free occurrence in `B`. A private lemma about agreement on free
variables lets the proof reuse the same witness in both directions.

The counterexample gives the outer `org` the value `"clinic"`. Alice works at
the lab, and only the clinic is in New Zealand. Moving the binder over
`Located(org, "nz")` captures that occurrence and changes the result from
true to false. The chapter closes by asking whether a single variable can
fill both a person position and a country position. That sort check belongs
to [S3](./surface-language-specification.md#q1s).

## Query contract

- Q1 keeps F0 declarations, ground assertions, and relation queries.
  In a formula atom, quoted strings are constants and identifiers are
  variables. The atom applies a previously declared base relation to
  one term per signature position. Only ground atoms can be asserted.
- All relation signatures share one namespace. The context stores each
  optional formula body under its signature name. A body's atoms resolve
  against the base relations declared at that point. Each request evaluates
  the body over the facts visible at
  that request.
- Conjunction `∧` groups to the right. A binder written `∃` takes one or
  more names and scopes over the
  formula after the comma. Multiple names abbreviate nested binders in
  written order, with the first name outermost. Parentheses can delimit
  a shorter scope. An inner binding takes precedence for occurrences of
  the same name.
- A definition's body can use its distinct header names and locally bound
  names. If a header parameter has no free occurrence in the body, any
  value in the active domain can fill its output position whenever the
  body holds. An empty header gives a Boolean query with zero output
  positions. A check evaluates a formula with no free variables.
- The active domain contains the constants that occur in the facts
  visible at the request. Variables range over that domain and literal
  terms denote themselves. A literal in a formula leaves the domain
  unchanged. An existential formula is false over an empty active
  domain. A query reports each satisfying output tuple once, in lexicographic
  order and with labels in header order. Each document starts with
  empty declarations and facts.

## December writing review

The reviewer followed the open person position from F0 into a formula with
a shared workplace witness. The grammar introduces named formulas before
elaboration puts header variables in scope. The evaluator explains why a
closed check can start with an empty assignment, and the scope law traces
the witness through both directions of the proof. All six sections passed
the final reading. The executable listings and proofs match `5a525a3`.

The HTML listings show Lean's `#eval` messages in output blocks below the
examples and through Verso's blue message underlines. This includes the
printed formulas and elaboration diagnostics.

## Verification

The chapter examples agree with the hand calculations. Focused document
checks exercised grouping, nested scopes, repeated variables, output order,
unused and shadowed parameters, empty results, zero-output definitions,
independent blocks, and diagnostics for scope, arity, and conflicting declarations.

The [evaluation module](../../LogicDsl/Logics/Relational/Q1/Evaluation.lean)
computes one answer for Alice with two witnesses. The
[laws module](../../LogicDsl/Logics/Relational/Q1/Laws.lean) proves the
binder-movement equivalence using a private lemma about free-variable agreement.
The scope counterexample evaluates to `(true, false)`. Lean reported only
`propext`, `Classical.choice`, and `Quot.sound` as axioms for the checked
results.

The library build and repository hook pass. The generated Verso chapter
was previewed in Chromium with all six sections in order.
