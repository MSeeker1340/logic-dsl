# Update Log

## 2026-12-09

- Added Baader’s ALC type-elimination notes as a reference for the O1
  and O2 checkers. [Ontology sources](./logic-languages.md#ontologies)

- Linked the description-logic references to the checked S7 examples of
  unnamed elements and shared denotation. [Ontology sources](./logic-languages.md#ontologies)

## 2026-12-01

- Updated the Lean resource links to the Lake configuration and book source. The OKF reference now covers the bundle format and validation tooling.

## 2026-11-28

- Moved the [writer’s guide](../../.agents/skills/logic-dsl-writing/SKILL.md) to the project scope with the other role instructions.

- Simplified the [writer’s handoff](../../.agents/skills/logic-dsl-writing/SKILL.md#writing-for-the-html-tutorial) to identify the passage and lead-in by location.

- Consolidated outline review and prose conventions in the [writer’s guide](../../.agents/skills/logic-dsl-writing/SKILL.md). Moved executable example conventions to the [implementer’s guide](../../.agents/skills/logic-dsl-implementation/SKILL.md#executable-examples-and-proofs).

## 2026-11-27

- Added a reader-context concept map to the completion criteria for major
  tutorial writes and rewrites. Writing pass

- Removed the imperative-phrasing rule from the [tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md#writing-an-increment-in-this-project) after review shifted to what the reader knows when each concept appears.

- Removed the exception for imperative phrasing and applied the rule
  across the book, including examples and declaration comments. [Tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md#writing-an-increment-in-this-project)

## 2026-11-26

- Restricted simple imperatives throughout the tutorial to cases with a
  specific reason, such as reader exercises. [Tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md#writing-an-increment-in-this-project)

- Clarified how to reason through design choices with readers in the
  [tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md#writing-an-increment-in-this-project).

- Made the [tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md#writing-an-increment-in-this-project)
  explicit about making and motivating syntax choices before encoding them.

- Updated the [query notation comparison](./query-notation.md) to call the Q1
  construct a relation definition.

- Reserved database terminology for a dedicated engineering comparison once
  a language family covers most of SQL's query expressiveness. [Tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md#writing-an-increment-in-this-project)

- Recorded the rule that `#eval` comments contain only the expected Lean
  output. [Example conventions](../../.agents/skills/logic-dsl-implementation/SKILL.md#executable-examples-and-proofs)

- Replaced the chapter-specific recap with [instructions for introducing a concept](../../.agents/skills/logic-dsl-writing/SKILL.md#introducing-a-concept), including how to review a motivation independently of its example.

- Updated the [tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md#writing-an-increment-in-this-project)
  to introduce each construct through the need it serves, then use an example
  to show how it meets that need.

- Added guidance on introducing a recursive type before walking through
  its constructors and using familiar logic to teach formal notation.
  [Tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md)

## 2026-11-25

- Put teaching prerequisites and the import convention in the
  [tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md).

- Removed the standalone ALC handoff page from the reference catalog. The
  [project log](../project/log.md) records the archive's provenance.
  Reconciled the notation comparison and tooling notes with the project's
  current choices. Removed discussion of exploratory arrow and statement
  query wrappers from the comparison and a tentative exhaustive-enumeration
  backend for bounded model finding from the source catalog.

- Compared [literate tutorial renderers](./lean.md#literate-tutorial-renderers)
  for Markdown source compatibility, HTML output, and executable examples.

- Aligned the F0 examples in the [tutorial writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md)
  with the chapter's vocabulary of assertions, ordered arguments, and facts.

## 2026-11-24

- Added an [author's guide to Lean tutorials](../../.agents/skills/logic-dsl-writing/SKILL.md)
  after reading the arithmetic evaluator and tail recursion passages in
  *Functional Programming in Lean* and the inductive types chapter in
  *Theorem Proving in Lean 4*. Recorded how to motivate the F0–Q1 transition
  and how to mark the boundaries of examples in the library source.

## 2026-11-20

- **Logical spelling alignment.** Updated the hypothetical DSL notation in
  the query comparison to use the canonical Unicode spelling.
- **Surface review handoff.** Updated the reference catalog and query-notation
  comparison to point to the shared surface core and implementation-round choices.

## 2026-11-19

- **Quoted graph names.** Updated the RDF and SPARQL comparisons to map
  source IRIs to quoted names in the DSL examples.
- **Named query comparisons.** Linked formula views to SQL view definitions
  and name-only requests to Soufflé output directives.
- **Surface example navigation.** Linked the query-notation comparison to the
  maintained side-by-side programs across the lineage.

## 2026-11-18

- **Graph name comparisons.** Updated the RDF and SPARQL references to describe
  how examples map source IRIs to simple DSL symbols.
- **Sequential context references.** Checked `DoElemCont` and
  `Lean.Parser.runParserCategory` in the pinned Lean 4.35.0 sources. A temporary
  parser probe accepted a declaration and a query both as document items and as
  standalone input. It also rejected an incomplete item. This establishes the
  shared-grammar parsing route for a potential REPL.
- **Q1S source guidance.** Linked the sorting sources and PLAI typing material to
  Q1S and stated the single-sorted baseline for the query notation comparison.
  Rechecked the primary sources for typed attributes and join diagnostics and
  retained the distinct roles of SMT-LIB, Soufflé, Alloy, and PLAI.

## 2026-11-06

- **Surface-design research retained**: Carried the query-notation source review
  from the S1 reference branch onto main as evidence for independent design
  review. It compares textbook calculus, rule/tableau, and Alloy constraint-block
  presentations with official implemented-language notation. Examples remain
  adaptations, not external interoperability tests or learning-outcome evidence.
  Updated its framing to the brace-free `#query` candidate and the main/reference
  separation without carrying the S1 implementation article or proof inventory.
- **Lean command distinction**: Retained the pinned 4.35.0 interaction manual
  and `elabCheckCore` source assessment: `#` is a convention, declarations are
  commands too, and ordinary results use source-associated messages rather than
  requiring direct console IO. A closed-formula DSL `#check` would have its own
  operation, distinct from Lean's term/type report.
- **Suspended typing context**: Retained SMT-LIB, Soufflé, and Alloy source entry
  points for later many-sortedness review, with no selected sorting discipline,
  lineage placement, or implementation. The overview owns that open decision.

## 2026-11-05

- **Phase-sized planning**: Updated resource guidance to select source
  assessments and proof goals during the active phase. Removed references to the
  retired detailed backlog and optional-extension task IDs; retained the source
  catalog as conceptual orientation.

- **Full scope audit**: Moved branch location, preservation evidence, and
  inspection commands into a dedicated deferred-reference concept. Updated the
  PLAI guide's examples and revisit triggers around the finite-facts/query start,
  removed leftover ALC-first framing and obsolete “read now” scheduling, and
  aligned workflow references with language implementation and pedagogical proofs.
  Preserved the earlier edition/page assessment; no new PDF review was performed.

- **Navigation**: Pointed the PLAI guide at the planned O1 fragment in the
  roadmap after removal of the standalone ALC case-study section.

- **Terminology**: Recorded primary-source support for “logic-based modeling
  languages” as the project umbrella, KRR as nearby research vocabulary, and the
  distinction between modeling and model-theoretic uses of “model”. Renamed the
  language-source catalog title while retaining its path and links.

- **Sources**: Added a primary-source assessment for the proposed language
  lineage using Soufflé, Simply Logical, Alloy, and W3C RDF/OWL/SPARQL/SHACL
  specifications, with optional CLP/ASP entry points. Recorded the planning depth
  and outstanding detailed semantics/algorithm assessments.
- **Alignment**: Made PLAI supplementary background and replaced its old
  declaration/continuation/binder stage route with language-driven revisiting
  triggers. The user reports a completed first read. This round did not repeat
  the earlier PDF pagination review. Updated the general catalog and Lean
  statement-elaboration reference so neither prescribes an API-driven stage.

## 2026-10-26

- **Reading guide**: Added a chapter-by-chapter PLAI 3.2.5 guide, using the author-linked PDF contents and targeted passages, with reading depth, stage timing, and logic-DSL adaptations. Linked it from the resource catalog and reference index.

- **Navigation**: Updated project links to the consolidated overview and roadmap/backlog.

- **Repository cleanup**: Removed the transfer-input catalog entry and moved original inputs outside the project tree. The original directory is ignored to prevent accidental staging.

- **Resources**: Added primary language-design sources, mapped the transfer document to digested concepts, and updated Lean/OKF workflow references. Removed exemplar-inspection commentary from current resource descriptions.

- **Skill revision**: Replaced the general scaffold skill reference with `lean-okf-project`, covering integrated mathematical research and Lean formalization.
- **Tooling**: Added the installed global workflow skill to the organization resources.
- **Creation**: Cataloged supplied handoff inputs, official Lean resources, the OKF format target, and the VBD organization reference.
