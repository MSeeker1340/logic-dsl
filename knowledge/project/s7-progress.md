---
type: Project Plan
title: "Description logics"
description: "Records the O1 and O2 ontology semantics, checked examples, entailment procedure, and writing handoff."
tags: ["s7", "description-logics", "alc", "ontology", "progress"]
timestamp: 2026-12-09T02:00:00Z
---

# Description logics

The maintainer accepted the S7 implementation at revision `db8cd9b` on
2026-12-09. O1 defines ALC concepts and general concept inclusions.
O2 adds named individuals and assertions. The
[public library](../../LogicDsl.lean) imports both, and the
[book](../../Book.lean) includes their literate sources. The
[surface specification](./surface-language-specification.md#o1-and-o2)
gives the syntax and compares it with OWL Manchester syntax.

## Interpretation and entailment

Each interpretation chooses a nonempty domain, a unary predicate for each
primitive concept name, and a binary predicate for each role name. The
Boolean constructors act on concepts at a single domain element.
An existential restriction requires a role successor in the filler
concept. A universal restriction requires every role successor to be in
the filler, so it holds at an element with no such successors. An inclusion
requires every member of the left concept to belong to the right concept.
The [O1 semantics](../../LogicDsl/Logics/Description/O1/Semantics.lean)
directly expresses these conditions in Lean's `Prop`.

A unary definition is expanded in the vocabulary visible at its declaration.
Every later use of its name denotes the expanded concept. General inclusions
can mention the same concepts on either side, including cyclic constraints.
Definition bodies are acyclic because they can refer only to preceding
declarations.

O2 interprets each declared individual name as a domain element.
The interpretation can assign the same element to several names and can
contain elements outside the range of the declared names. An assertion
tests membership or a role edge at the designated elements.
The [O2 semantics](../../LogicDsl/Logics/Description/O2/Semantics.lean)
reuses O1 concept and inclusion satisfaction.
[OWL 2 Direct Semantics, sections 2.2–2.5](https://www.w3.org/TR/owl2-direct-semantics/#Interpretations) · [OWL 2 Primer, sections 4.7 and 5.2](https://www.w3.org/TR/owl-primer/#Equality_and_Inequality_of_Individuals)

## Entailment checks

`#check` asks whether a sentence holds in every model of the ontology
preceding the request. It reports `Entailed.` or `Not entailed.` The
document contains only ontology vocabulary and sentences. The checker works
on the elaborated ontology and reports the result without printing a
countermodel. The semantic propositions in Lean quantify over arbitrary
domains, and an inconsistent ontology entails every claim.

### O1 type elimination

The [O1 checker](../../LogicDsl/Logics/Description/O1/Check.lean) collects
the named concepts and role restrictions appearing inside the axioms or
claim, including within restriction fillers. A type assigns a truth value
to each of those subexpressions at one domain element. The values of
Boolean combinations follow from that assignment. An initial candidate
type must satisfy every inclusion at its element.

A proposed role edge must respect every true universal restriction and every
false existential restriction on that role at the source. A true existential
restriction needs an allowed edge to a type that satisfies its filler.
A false universal restriction needs an allowed edge to a type that fails
its filler. Each round removes types with a missing witness, and every
round that changes the set removes at least one type.
[Baader's ALC type-elimination algorithm](https://lat.inf.tu-dresden.de/teaching/ws2017-2018/DL/dl4ho.pdf#page=23)

Every type realized in a model passes the initial inclusion checks. In each
round its actual witnesses also have surviving types, so the round
preserves the realized types. Conversely, the final nonempty set of types
forms a model. Use a domain element for each surviving type and include
every allowed edge between them. The witness checks and edge restrictions
make each role restriction agree with its assigned truth value, by
induction on the filler. Thus an inclusion fails exactly when a surviving
type satisfies its left concept and fails its right concept.

### O2 individual assignments

The [O2 checker](../../LogicDsl/Logics/Description/O2/Check.lean) chooses a
surviving type for each name mentioned by the assertions, checks its
required concept memberships, and verifies that every asserted role edge
is allowed. A model supplies such an assignment. Conversely, given an
assignment, use an anonymous element for each surviving type and a named
copy for each individual name. Include allowed edges from every element
to the anonymous elements and add the asserted edges between named
elements. Anonymous elements already supply every necessary witness, and
each added edge obeys its source's restrictions. Names mentioned only in
declarations can denote any element because the domain is nonempty.

A concept assertion fails if adding the negated concept at that individual
still leaves a model. For an inclusion, the checker also requires a
surviving type that violates it. A positive role assertion follows if it
was asserted or if the ontology has no model. In every other case the
construction above can omit the requested edge. Using named copies for this
construction is possible because the language has neither individual
equality nor constructs that constrain how many successors an element has.
The semantics continues to permit names to share a denotation.

These arguments justify the decision procedure for the implemented
fragment. Lean checks termination of the code and the worked countermodels
in the semantics modules. The correspondence between the checker and the
semantics is argued above. Enumerating candidate types can be exponential
in the number of relevant subexpressions, and O2 can try many
assignments of surviving types to names.

## Checked examples

In the [O1 document](../../LogicDsl/Logics/Description/O1/Document.lean),
`Employed` denotes the elements with a `Works` successor in `Organization`.
`LabStaff ⊑ Employed` makes that witness available for each member of the
lab's staff in every model. The same witness belongs to `⊤`, proving
`LabStaff ⊑ ∃ Works.⊤`. The second document reports `Not entailed.`
The [semantics example](../../LogicDsl/Logics/Description/O1/Semantics.lean)
exhibits a model with one element and no `Works` edges. The element satisfies
`∀ Works.Organization` and fails `∃ Works.⊤`, refuting the inclusion.

In the [O2 document](../../LogicDsl/Logics/Description/O2/Document.lean),
every person has a parent who is a person. Given `Person(alice)`,
`#check HasParent(alice)` succeeds in every model. The next check reports
`Not entailed.` for `Parent(alice, bob)`. In the
[semantics example](../../LogicDsl/Logics/Description/O2/Semantics.lean),
both names denote `false`, both elements belong to `Person`, and every
element has `true` as its only parent. The ontology holds and `Parent(false, false)` fails.
After the document asserts `Parent(alice, bob)`, the same check reports
entailment.

## Writing handoff

Use the accepted implementation and the reading order in the
[O1 contents](../../LogicDsl/Logics/Description/O1.lean) and
[O2 contents](../../LogicDsl/Logics/Description/O2.lean). Both match the
[book's section order](../../Book.lean).

Start with the employment inclusion and follow its witness within an
arbitrary interpretation. The empty-role countermodel then illustrates
what a universal restriction means at an element without successors.
Use the parent example to introduce individual denotation and explain why
the existence of a parent gives no particular named role edge. Compare
these checks with M1's bounded model requests using the quantification
over all models and the worked countermodels.

## Chapter 7 writing review

The chapter introduces entailment through the change from M1's bounded
model request to a claim about every model. O1 follows the lab-staff
witness and uses an empty role to distinguish universal and existential
restrictions. O2 uses the unnamed-parent countermodel to distinguish
a witness from a particular named edge. The checker sections explain
how surviving types give models and how asserted edges constrain type
assignments to names.

Independent first-reader review covered all twelve sections and checked
the revised passages. Revisions clarified the scope and spelling of
restriction fillers, the role of declaration labels, and the connection
from type assignments to nonempty models. The prose also distinguishes
a document's accumulated premises from a claim it checks.

The twelve Lean modules match the accepted revision `db8cd9b` outside
comments and layout. The book keeps their order and heading levels and
uses tutorial rendering at the existing `Description-logics/` address.

## Verification

The checks below apply to the accepted implementation.

- `lake --quiet build` checked the library, the worked countermodels,
  and the executable. The commit hook also validated OKF and regenerated
  the Verso book.
- `lake env lean` on each [O1](../../LogicDsl/Logics/Description/O1/Document.lean)
  and [O2](../../LogicDsl/Logics/Description/O2/Document.lean) document
  reproduced every expected `#check` result in source order.
- `lake env lean /tmp/logic-dsl-s7-pure-check.lean` checked exact
  responses for repeated type elimination,
  cyclic ontologies, restriction dualities, mandatory and absent role
  edges, and inconsistency through the aggregate import.
- Separate parser checks rejected the former Lean-evidence syntax. An
  independent enumeration of one- and two-element interpretations found
  countermodels for 148 sampled O2 checks. The checker reported
  non-entailment for each of those checks.

The initial Lean-evidence implementation was checked at revision
`4018314`. Its verification history is preserved in Git.
