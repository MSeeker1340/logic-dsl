---
type: Project Reference
title: "Relational Modeling"
description: "Records the R1 relational algebra and M1 bounded model-search contracts, checked examples, and verification limits."
tags: ["relational-algebra", "model-finding", "r1", "m1", "tutorial"]
timestamp: 2026-12-11T00:00:00Z
---

# Relational modeling

The S6 implementation pass is complete. The public entry points are
[R1](../../LogicDsl/Logics/Relational/R1.lean) and
[M1](../../LogicDsl/Logics/Relational/M1.lean). Both use sequential
`dsl { … }` documents. With several fragments imported, use
`dsl r1 { … }` or `dsl m1 { … }` to select the parser explicitly.
The [surface specification](./surface-language-specification.md#r1-and-m1)
gives their common notation.

## Chapter 6 writing review

The chapter starts from the purpose of relation algebra. Returning a
relation from each operation lets a modeler compose constructions, name
their intermediate results, and reason about their equivalence.
The employment trace follows a mismatched product tuple through selection,
then follows two surviving witnesses through projection to one pair.
The positive-path proof distinguishes induction on the vertex fold from
induction on a path. M1 reuses the projection and closure in sentences,
with one failed domain and one satisfying model for each example.

Independent first-reader review covered all twelve sections and the
transition between R1 and M1. Revisions corrected the comparison with
Q1’s active domain, distinguished output labels from membership in an
algebraic law, and explained how closure through an earlier vertex
survives later steps. The module comparison uses `88d59e0`, which
includes the checked classical algebra and the current listing format.
Chapter 6 uses the original HTML path `Relational-modeling/`.

## R1 contract

R1 develops classical relational algebra over finite sets of tuples, then
adds positive transitive closure. A definition header supplies renaming,
including when its body is just a reference to an existing relation.

A signature-only declaration introduces a primitive relation whose tuples come
from the facts above a request. A definition computes a relation from its
body. Every body reference must already be declared. Facts can supply tuples
for primitive relations only. A named query recomputes the definitions in
declaration order using the facts at that position. Results are sets of tuples,
formatted in lexicographic order with the declared position labels.

- `σ(org = "lab") Works` keeps each input tuple whose organization is the
  lab. Either side of the equality can be a position label or a quoted
  literal. A position label must identify exactly one input position.
  Selection preserves the input positions and their labels.
- `Works × Location` concatenates every left tuple with every right tuple.
  Its labels are the two input label lists in order. A definition can
  rename repeated labels so a later selection or projection can refer to
  each position separately.
- `π(person, org) Works` keeps the indicated tuple positions in that
  order. Each requested label must identify exactly one position of the
  operand and may appear only once in the projection. Duplicate resulting
  tuples count once. An empty projection produces the empty tuple exactly
  when the input contains at least one tuple.
- `Works · Located` composes two relations by matching the last value of
  a `Works` tuple with the first value of a `Located` tuple. Both relations
  must have positive arity. The resulting tuple contains the remaining
  values from the left tuple followed by those from the right tuple.
  If a label identifies more than one of those positions, a projection
  using that label is ambiguous.
- `A ∪ B` and `A ∖ B` require equal arities and compare tuples by position.
  Their output takes its labels from the left operand.

The header of a definition must give one label per position produced by the
expression. These labels identify the positions when later expressions refer
to the defined relation. Selection and projection bind more tightly than
product and composition, which bind more tightly than union and difference.
Binary operators at the same precedence associate to the left. Parentheses
override grouping. R1 uses a single unsorted domain. Equalities are the
primitive selection tests. Nested selections express conjunction, union
combines alternative selections, and difference removes tuples that pass
a selection.

In the [R1 document](../../LogicDsl/Logics/Relational/R1/Document.lean), Alice
works at the lab and the clinic. The document renames the organization
position of `Located` to `site`, pairs employment with location using
product, selects `org = site`, and projects person and country. Composition
gives the same answer on this example. Initially only the lab is located in
New Zealand, so the first `InCountry` query gives the tuple pairing Alice
with New Zealand. After the clinic gets the same location and Bob starts
working there, both matches for Alice yield the same tuple, and Bob
contributes a second tuple.

```text
[{person: "alice", country: "nz"}, {person: "bob", country: "nz"}]
```

### Positive transitive closure

`Edge⁺` denotes reachability by a path of positive length and requires
a binary relation. It retains the operand's labels and binds more tightly
than the prefix operators. A cycle can make a vertex reachable from itself.

The same [R1 document](../../LogicDsl/Logics/Relational/R1/Document.lean)
combines trails and shuttles by union. Composition gives paths of exactly
two steps, and positive closure also finds the three-step path from the lab
to the station. Difference removes every directly connected pair, including
the lab and museum pair that also has a two-step path. Projecting the
remaining pairs onto their destination gives `"park"` and `"station"`.

## R1 laws

[Lean's proofs](../../LogicDsl/Logics/Relational/R1/Laws.lean) characterize
membership in selection, product, projection, composition, union, and
difference. In the composition law, the witness is a value shared by the final position of the
left tuple and the initial position of the right tuple. The projection law
uses the position indices produced by elaboration. Those indices are valid
for each input tuple in a well-formed document.

For every supplied instance, `A · (B ∪ C)` contains exactly the same
tuples as `(A · B) ∪ (A · C)`. The theorem compares membership so the
order of the underlying Lean lists plays no role.

For binary input, `transitiveClosure_isLeastFixedPoint` proves that the
relation computed for `Edge⁺` is the smallest solution of
`X = Edge ∪ (Edge · X)` under inclusion. The proof characterizes the
computed pairs as positive-length paths. Each evaluation step keeps old
pairs and combines paths through one vertex. Processing a new vertex
preserves the ability to combine paths through any previously processed
vertex. The first edge of a path supplies such a vertex for combining
that edge with the rest of the path. Conversely, each new pair comes
from concatenating two paths. The path characterization also shows why
any solution of the equation contains all computed pairs.

The equation is the same one expressed by the two positive reachability
rules in [D1](./s4-progress.md). R1's theorem concerns its own evaluator
and assumes every input tuple has arity two.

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
the quantifiers `∃` and `∀`. Membership requires one term per tuple position.
Negation binds tightest among the connectives, followed by conjunction,
disjunction, and implication. Binary connectives associate to the right.
A formula in a quantifier's scope can use the bound names. Each quantifier
ranges over the entire domain, including atoms absent from all tuples.
Only preceding relation declarations and constraints contribute to a model
request. Requests preserve the context.

`#query model for n;` searches **one shared, nonempty domain with at most
`n` atoms**, starting from the smallest possible size. Every distinct
quoted name in the visible definitions and constraints names a distinct
atom and counts toward the bound. The search may add unnamed atoms, displayed with fresh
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
The second requires a `Works` tuple with Alice in the first position,
because `Employed` projects that position. The third rules out
`Works("alice", "alice")`. The request for scope 1 exhausts its candidates.
The request for scope 3 returns a two-atom model.

```text
Domain = ["alice", "$0"]
Person = [{person: "alice"}]
Works = [{person: "alice", org: "$0"}]
Employed = [{person: "alice"}]
```

The graph document requires `"start"` to reach `"end"` and forbids the
direct edge. Scope 2 fails, since loops cannot take a path from one named
vertex to the other. Scope 3 succeeds with `"start" → "$0" → "end"`.

A future M1 `Edge*` expression can extend `Edge⁺` with the zero-step pairs
`(vertex, vertex)` for every atom in the candidate domain, including atoms
absent from `Edge`.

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

## Writing handoff

Introduce relations, tuples, and tuple positions through the employment and
reachability examples. Use the employment example to develop the classical
operations before introducing positive closure with the graph example.
The [database sidenote](../../LogicDsl/Logics/Relational/R1/Laws.lean)
follows the R1 laws. It reuses the employment facts to explain why a
database can store employment and location separately and derive
person–country pairs with a SQL join. The trail-and-shuttle comparison
then uses `UNION`, a recursive query, and `EXCEPT` for the remaining R1
operators. Both SQL examples were checked in SQLite against the R1 results.
Additional checks covered repeated employment matches, a location update,
a shared graph edge, and a cycle.

## Verification and limits

The original implementation was checked at revision `9a83ebe`.

- `lake build LogicDsl.Logics.Relational.R1 LogicDsl.Logics.Relational.M1`
  and `lake build` checked the modules and their public examples.
- `lake env lean /tmp/logic-dsl-s6-check.lean` checked exact output and
  diagnostics through the aggregate import. Cases included projection order
  and ambiguity, duplicate tuples, closure on a cycle, nullary relations,
  sequential constraints, scope zero, fresh names, and unbound variables.
- The implementation commit hook validated OKF, built Lean, and regenerated
  the Verso book.
- The terminology revision passed `lake --quiet build` and exact checks
  for composition, its positive-arity diagnostics, and the bounded
  reachability example through the aggregate import.
- The postfix revision passed `lake --quiet build` and exact checks
  combining closure with grouping, projection, and composition.
- The R1 example, laws, and least fixed-point theorem passed focused Lean
  checks and the full build. Exact-output checks through the public R1
  import covered the graph document and a cycle with positive paths
  returning to their starting vertices.
- The classical core revision passed `lake --quiet build` and exact-output
  checks through the aggregate entry point. They covered label and literal
  selection, ambiguous and unknown labels, product with a nullary
  relation, agreement of the employment join with composition, and scope
  counting for literals in both M1 definitions and constraint expressions.

The worked outputs are executable observations. Lean checks termination of
the definitions, including descent into parsed syntax and the finite tuple
search. Lean proves the path characterization and least fixed-point property
of positive closure. The model-search argument above is informal.
Solver soundness and completeness against an independent
semantics remain possible proof goals. The implementation uses no external
solver. A bounded counterexample request remains a surface extension.
