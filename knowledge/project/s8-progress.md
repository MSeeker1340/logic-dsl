---
type: Project Plan
title: "Graphs"
description: "Records the checked graph representation, schema inference, bag queries, validation, and the S8 writing handoff."
tags: ["s8", "graphs", "schema-inference", "queries", "validation"]
timestamp: 2026-12-09T06:29:05Z
---

# Graphs

S8 completes the implementation pass at checked source revision `5dc4838`.
The four graph fragments are public
through [LogicDsl](../../LogicDsl.lean), with literate sections registered in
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
employer and the lab-class member are two occurrences of the same blank node.
Checking that member through `workplace` returns `true`. Checking with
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

The [evaluator](../../LogicDsl/Logics/Graph/G2/Evaluation.lean) composes
class inclusions and propagates instances, composes named property
inclusions and lifts edges, and classifies edge subjects and objects
using the declared domain and range. Multiple rounds let facts derived
by one rule support another. The closure adds no fresh endpoints. A
derived property is an existing property, a named endpoint of a schema
triple, or `"is_instance_of"`. The finite candidate list covers those
positions. Lean verifies that each recursive round removes at least one
candidate. The implementation uses explicit candidate enumeration and
pairwise rule matching.

In the [G2 document](../../LogicDsl/Logics/Graph/G2/Document.lean), the blank
workplace becomes an organization after the class inclusion is added.
A second check uses the property inclusion to derive that Alice is
affiliated with the workplace, and then the range to infer the workplace's
affiliation class. The formal termination proof and executable checks
support this selected closure. A general G2 soundness and completeness
theorem against an interpretation is open.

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
antecedent selects the people. Alice has an employer witness and Ben does
not, so the first report is `[{person: "ben"}]`. Adding Ben's employment
makes the report `[]`. Q2 and V1 documents use the asserted graph at their
request position. Lean callers can explicitly pass the result of
`G2.materialize` to `Q2.Query.answers` or `V1.Predicate.violations`.

## Verification and writing handoff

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
