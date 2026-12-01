---
type: Project Reference
title: "Relational Modeling"
description: "Records the R1 relational algebra and M1 bounded model-search contracts, checked examples, and verification limits."
tags: ["relational-algebra", "model-finding", "r1", "m1", "tutorial"]
timestamp: 2026-12-01T07:11:01Z
---

# Relational modeling

The S6 implementation pass is complete. The public entry points are
[R1](../../LogicDsl/Logics/Relational/R1.lean) and
[M1](../../LogicDsl/Logics/Relational/M1.lean). Both use sequential
`dsl { … }` documents. With several fragments imported, use
`dsl r1 { … }` or `dsl m1 { … }` to select the parser explicitly.
The [surface specification](./surface-language-specification.md#r1-and-m1)
gives their common notation.

## R1 contract

A signature-only declaration introduces a primitive relation whose tuples come
from the facts above a request. A definition computes a relation from its
body. Every body reference must already be declared. Facts can supply tuples
for primitive relations only. A named query recomputes the definitions in
declaration order using the facts at that position. Results are sets of rows,
formatted in lexicographic order with the declared position labels.

- `π(person, org) Works` selects the listed columns in that order.
  A projection label must name one column of the operand and each requested
  label must be distinct. Projection removes duplicate rows. An empty
  projection produces the empty tuple exactly when the input has a row.
- `Works · Located` matches the last column of `Works` with the first
  column of `Located`. Each input needs at least one column. The joined
  row keeps the other columns in their original order. If the labels
  of those columns repeat, a projection using such a label is ambiguous.
- `A ∪ B` and `A ∖ B` require equal arities and compare tuples by position.
  Their output takes its labels from the left operand.
- `⁺ Edge` denotes reachability by a path of positive length and requires
  two columns. It retains the operand's labels. A cycle can make a
  vertex reachable from itself.

A definition's header must have the same length as the expression's output.
Its labels become the column names for later uses, so the header can rename
columns. Projection and closure bind more tightly than composition.
Composition binds more tightly than union and difference. Binary operators
at the same precedence associate to the left. Parentheses override grouping.
R1 uses one universe of unsorted values and compares join keys by equality.

In the [R1 document](../../LogicDsl/Logics/Relational/R1/Document.lean), Alice
works at the lab and the clinic. Initially only the lab is located in New
Zealand, so the first `InCountry` query gives one Alice–NZ row. After the
clinic gets the same location and Bob starts working there, the two matches
for Alice collapse to one row, and Bob supplies a second row:

```text
[{person: "alice", country: "nz"}, {person: "bob", country: "nz"}]
```

## M1 contract

M1 interprets declarations in a candidate structure. The search can choose
any subset of the possible tuples for each signature-only relation. A
definition evaluates its R1 expression over the candidate and has no
independent tuple choices. Each closed sentence must hold, including a
ground assertion such as `Person("alice");`. That assertion requires the
specified tuple and permits further tuples if other constraints allow them.
A sentence can also constrain a derived relation.

Formulas admit named atoms, unary membership `p ∈ Employed`, tuple membership
`(p, o) ∈ Works`, term equality, the connectives `¬`, `∧`, `∨`, `→`, and
the quantifiers `∃` and `∀`. Membership requires one term per column.
Negation binds tightest among the connectives, followed by conjunction,
disjunction, and implication. Binary connectives associate to the right.
A formula in a quantifier's scope can use the bound names. Each quantifier
ranges over the entire domain, including atoms absent from all tuples.
Only preceding relation declarations and constraints contribute to a model
request. Requests preserve the context.

`#query model for n;` searches **one shared, nonempty domain with at most
`n` atoms**, starting from the smallest possible size. Every distinct
quoted name in the visible constraints names a distinct atom and counts
toward the bound. The search may add unnamed atoms, displayed with fresh
labels such as `"$0"` that cannot collide with visible literals. For a
domain of size `k`, an arity-`a` primitive relation has `k^a` possible
tuples. A nullary relation has one possible tuple, the empty tuple.

A successful request prints the domain and each relation in declaration
order, including derived relations. An exhausted request reports
`No model within scope n.` Scope zero admits no nonempty domain. The search
size can grow exponentially in the total number of candidate tuples.

## Checked models

The [M1 document](../../LogicDsl/Logics/Relational/M1/Document.lean) requires
Alice to be a person, all people to be employed, and all employment tuples
to have distinct endpoints. Alice is required by the first sentence.
The second requires a row starting with Alice in `Works`, because
`Employed` projects its first column. The third rules out
`Works("alice", "alice")`. The request for scope 1 exhausts its candidates.
The request for scope 3 returns this two-atom model:

```text
Domain = ["alice", "$0"]
Person = [{person: "alice"}]
Works = [{person: "alice", org: "$0"}]
Employed = [{person: "alice"}]
```

The graph document requires `"start"` to reach `"end"` and forbids the
direct edge. Scope 2 fails, since loops cannot take a path from one named
vertex to the other. Scope 3 succeeds with `"start" → "$0" → "end"`.

## Why finite search is enough within the scope

The search fixes one representative domain for each permitted size. The
language can distinguish quoted names and the equality of atoms. Renaming the
other atoms preserves equality, membership, the relational operators, and
quantifier truth. Thus any matching interpretation on another domain of the
same size has a counterpart on the chosen domain. At that size each search
branch fixes one candidate tuple's membership, so the leaves cover every set
of primitive tuples. The ordered definitions then determine the rest of
the model. This reasoning assumes well-formed declarations and closed
constraints, as checked by document elaboration.

## Verification and limits

Checked implementation revision: `9a83ebe`.

- `lake build LogicDsl.Logics.Relational.R1 LogicDsl.Logics.Relational.M1`
  and `lake build` checked the modules and their public examples.
- `lake env lean /tmp/logic-dsl-s6-check.lean` checked exact output and
  diagnostics through the aggregate import. Cases included projection order
  and ambiguity, duplicate tuples, closure on a cycle, nullary relations,
  sequential constraints, scope zero, fresh names, and unbound variables.
- The implementation commit hook validated OKF, built Lean, and regenerated
  the Verso book.

The worked outputs are executable observations. Lean checks termination of
the definitions, including descent into parsed syntax and the finite tuple
search. The model-search argument above and the positive closure invariant
are informal. Solver soundness and completeness against an independent
semantics remain possible proof goals. The implementation uses no external
solver. A bounded counterexample request remains a surface extension.
