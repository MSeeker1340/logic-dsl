---
type: Project Plan
title: "Graphs"
description: "Records the checked graph representation, schema inference, bag queries, validation, and the reviewed Chapter 8 tutorial."
tags: ["s8", "graphs", "schema-inference", "queries", "validation"]
timestamp: 2026-12-09T06:29:05Z
---

# Graphs

S8 completed the implementation pass at revision `5dc4838`. The
maintainer accepted the explicit G2 syntax, verified at revision `b142232`.
The four graph fragments are public through [LogicDsl](../../LogicDsl.lean), with literate sections registered in
[Book.lean](../../Book.lean). The [surface specification](./surface-language-specification.md#g1-and-g2)
records the document tags and request behavior. The
[graph language sources](../references/logic-languages.md#graph-representation-inference-querying-and-validation)
give the RDF, SPARQL, and SHACL comparisons.

## G1 · A graph and its interpretation

Each block starts with an empty context. It can declare one triple relation
with three distinct position labels. A bare declaration creates a blank node
with a fresh handle within the block. The checked syntax distinguishes a
named term from a blank node even when their text is identical. A graph is a
set of triples. Properties are quoted names, and subject and object positions
accept named terms or declared blank nodes.

In the [G1 document](../../LogicDsl/Logics/Graph/G1/Document.lean), Alice's
employer and the workplace located in New Zealand are the same blank node.
Checking its location through `workplace` returns `true`. Checking with
`"workplace"` returns `false`. A check with a bare handle asks about the
node already identified by that handle in the current document.

The [G1 semantics](../../LogicDsl/Logics/Graph/G1/Semantics.lean) uses one
existential assignment of witnesses for the entire graph. Lean proves that
a triple with named endpoints is entailed exactly when it belongs to the
graph. For the reverse direction, the canonical interpretation uses terms
as its domain and uses graph membership as its edge relation. Other models
may interpret distinct names or blank nodes as the same element. The
theorem concerns this G1 interpretation and claims with named endpoints.

## G2 · Selected schema closure

The surface forms `subclass`, `subproperty`, `domain`, `range`, and
`instance_of` elaborate to dedicated constructors in the
[G2 abstract syntax](../../LogicDsl/Logics/Graph/G2/AbstractSyntax.lean).
Ordinary triples carry graph property names, so the same spelling can be
used in a graph edge independently of the schema vocabulary.

The [evaluator](../../LogicDsl/Logics/Graph/G2/Evaluation.lean) composes
class and property inclusions, propagates memberships and edges along them,
and classifies edge subjects and objects using domain and range. One
round's conclusions can serve as premises in the next. Derived inclusions
use endpoints from asserted inclusions. Derived edges preserve both
endpoints of an asserted edge and use a superproperty. A derived
membership uses a node from an edge or an asserted membership, and a
class drawn from the schema. Lean verifies that each recursive round
removes at least one candidate. A general soundness and completeness
theorem against an interpretation remains open.

In the [G2 document](../../LogicDsl/Logics/Graph/G2/Document.lean), the
edge with property `"subclass"` leaves the organization membership
check false. The explicit `subclass` statement makes that check true.
The final check first uses `subproperty` to derive that Alice is
affiliated with the blank-node workplace, and then uses `range` to
infer the workplace's affiliation class.

## Q2 · Matches and projection

A query definition binds its variables in the header. Every variable must
occur in the pattern, including variables that match named properties.
Matching extends an assignment one triple at a time. A repeated variable
keeps the value already assigned. A projection selects from the columns
still visible in an earlier definition.

In the [Q2 document](../../LogicDsl/Logics/Graph/Q2/Document.lean), Alice
works at the lab and at a blank-node workplace, both in New Zealand.
The two full matches contain different organizations. The projection
reports `[{person: "alice"}, {person: "alice"}]`. Repeated graph assertions
still insert just one triple. Multiplicity comes from distinct matches
whose visible columns agree.

## V1 · Finding violations

The validation domain consists of nodes occurring as subjects or objects in
the graph supplied for the request. The predicate takes its parameters in
header order. Formula variables resolve to a parameter or the nearest
existential binder. Objects and subjects may match blank nodes through their
assigned values. Predicate bodies use triple membership, conjunction,
implication, and existential binding.

In the [V1 document](../../LogicDsl/Logics/Graph/V1/Document.lean), the
antecedent selects people assigned to a project. Ben lacks an employer
witness, so the first report is `[{person: "ben"}]`. Adding Ben's employment
makes the report `[]`.

Q2 and V1 documents use the asserted graph at their request position.
After calling `G2.materialize`, Lean callers can pass `closure.graph` to
`Q2.Query.answers` or `V1.Predicate.violations` for ordinary edges.
To include class memberships, callers can supply their chosen property
to `closure.exportGraph`. The resulting graph retains all ordinary edges
and projects each membership to a triple.

## Verification and writing handoff

The G2 revision passed `lake --quiet build LogicDsl.Logics.Graph.G2`,
direct `lake env lean` runs of G2's `Evaluation.lean` and `Document.lean`,
and the commit hook's OKF validation, Lean build, and Verso generation.
A focused Lean regression checked all six rules, cycles, blank-node scope,
and that ordinary properties with the former schema spellings have no
special interpretation. It also checked that choosing `"has_class"` at
export exposed two people to Q2 and reported Ben's missing employer in V1.

At the original S8 closeout:

- `lake --quiet build LogicDsl Book` passed. The source commit hook also
  passed OKF validation, `lake --quiet build`, and Verso book generation.
- `lake env lean LogicDsl/Logics/Graph/<fragment>/Document.lean` passed for
  G1, G2, Q2, and V1. All reported values matched their adjacent comments.
- A focused `lake env lean` regression through the aggregate `LogicDsl`
  import checked the six G2 rules and cyclic closure, graph-local blank
  handles, vocabulary diagnostics, repeated pattern variables, duplicate
  triples, and empty-header projection. It also checked that explicit
  materialization exposed two people to Q2 and one violation for Ben
  to V1 on a graph where the asserted triples yielded neither result.

The writing sequence follows the book. Introduce the shared blank-node
witness in G1, derive a consequence through more than one schema rule in
G2, then trace the two Q2 matching assignments through projection. In V1,
trace the assignment that makes the implication false, then recheck after
adding its witness. The G1 theorem applies throughout the stated G1 model
class. The G2, Q2, and V1 document outcomes are executable examples.

## Chapter 8 writing review

The chapter follows the shared workplace from G1's existential
interpretation into G2's schema rules. It traces Q2's two full matches
for Alice through a projection and follows V1's missing employer
witness from the first validation report to the repaired graph.
The final section shows how a Lean caller can supply a materialized
graph when querying or validating.

Independent first-reader review covered all 21 sections. The revisions
clarified the roles of edge properties and position labels, the scope of
the G1 entailment theorem, the invariant behind G2's closure loop, and
the difference between a full match and the row Q2 displays. They also
made V1's existential grouping and graph-relative witnesses explicit.
A second reading checked those explanations and prompted the argument
that later G2 rounds stay within the original candidate bounds.

The Lean source matches revision `88d59e0`, which includes the
accepted implementation and its subsequent example and layout updates,
outside module prose and blank lines. [Book.lean](../../Book.lean)
keeps the same module order and renders all 21 sections as tutorials.
