---
type: Project Plan
title: "Description logics"
description: "Records the O1 and O2 ontology semantics, checked examples, evidence contract, and writing handoff."
tags: ["s7", "description-logics", "alc", "ontology", "progress"]
timestamp: 2026-12-09T02:00:00Z
---

# Description logics

The S7 implementation pass is complete. O1 defines ALC concepts and general
concept inclusions. O2 adds named individuals and assertions. The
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

## Evidence contract

A request checks the ontology at its position in the document. The Lean
proposition for entailment quantifies over all interpretations at an
arbitrary universe level. In particular, it has no domain-size parameter.
An inconsistent ontology entails every claim under this definition.

The default check unfolds satisfaction and tries Lean's `grind` tactic.
`Entailed.` reports that Lean checked a proof. A user may supply a Lean
proof with `using` followed by a Lean term. With
`with countermodel`, the user supplies a domain in Lean's `Type`,
an interpretation, a proof that it satisfies every preceding sentence,
and a proof that the claim fails there. Lean checks all of this before
reporting `Not entailed. Countermodel verified.` The temporary theorem used
for each check is discarded. Evidence that depends on `sorry` is rejected.

If default proof search fails, the request reports
`Inconclusive. Supply a proof or a countermodel.` Invalid explicit evidence
and ill-formed sentences produce diagnostics. A complete automatic decision
procedure and automatic countermodel construction are future work.

## Checked examples

In the [O1 document](../../LogicDsl/Logics/Description/O1/Document.lean),
`Employed` denotes the elements with a `Works` successor in `Organization`.
`LabStaff ⊑ Employed` makes that witness available for each member of the
lab's staff in every model. The same witness belongs to `⊤`, proving
`LabStaff ⊑ ∃ Works.⊤`. The second document references the theorem
`Examples.emptyWorksCountermodel` from the
[semantics module](../../LogicDsl/Logics/Description/O1/Semantics.lean).
Its model has one element and no `Works` edges. The element satisfies
`∀ Works.Organization` and fails `∃ Works.⊤`, refuting the inclusion.

In the [O2 document](../../LogicDsl/Logics/Description/O2/Document.lean),
every person has a parent who is a person. Given `Person(alice)`,
`#check HasParent(alice)` succeeds in every model. The next check supplies a
two-element countermodel for `Parent(alice, bob)`. Both names denote
`false`, both elements belong to `Person`, and every element has `true`
as its only parent. The ontology holds and `Parent(false, false)` fails.
After the document asserts `Parent(alice, bob)`, the same check reports
entailment.

## Writing handoff

Start with the employment inclusion and follow its witness within an
arbitrary interpretation. The empty-role countermodel then illustrates
what a universal restriction means at an element without successors.
Use the parent example to introduce individual denotation and explain why
the existence of a parent gives no particular named role edge. Compare
these checks with M1's bounded model requests using the quantification
over all models and the explicit countermodel.

## Verification

The original implementation was checked at revision `4018314`.

- `lake build LogicDsl.Logics.Description.O2` built O1 and O2 and ran their
  document examples. `lake --quiet build` checked the full library and executable.
- `lake env lean /tmp/logic-dsl-s7-check.lean` checked exact output through
  the aggregate import. Cases covered selected and unqualified documents,
  Boolean concepts and role restrictions, a compound assertion, sequential
  checks, explicit entailment evidence and a countermodel, wrong vocabulary
  kinds, forward references, duplicates, and rejection of `sorry`.
- The implementation commit hook validated OKF, built Lean, and regenerated
  the Verso book.
- After the example switched to lab staff, `lake build LogicDsl.Logics.Description.O1`
  confirmed that the revised inclusion is entailed and the second example
  still has a verified countermodel.
- The focused O1 and O2 build checked both documents again after O1
  began referencing its countermodel by name.
