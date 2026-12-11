# Update Log

## 2026-12-11

- Updated the README for all eight chapters, added the project license, and
  configured Lean CI to publish the Verso export to GitHub Pages.

- Chapter 8 now renders the G1, G2, Q2, and V1 modules as tutorials with checked results. [Writing review](./project/s8-progress.md#chapter-8-writing-review)

- Rewrote Chapter 6 from the checked implementation and restored tutorial rendering at its original address. [Writing review](./project/s6-progress.md#chapter-6-writing-review)

- Chapter 5 now renders all six Horn programming sections as tutorials with checked examples. [Writing review](./project/s5-progress.md#chapter-5-writing-review)

## 2026-12-10

- Chapter 4 now teaches positive rules and stratified negation in the D1 and D2 library modules and renders both parts as tutorials. [Datalog writing review](./project/s4-progress.md#chapter-4-writing-review)

- Aligned the global preface with the project scope and reader prerequisites. [Project overview](./project/overview.md)

- The opening Verso chapters now hide Lean file setup and carry the staffing example from fact membership through binder movement. [F0 review](./project/s1-progress.md#december-writing-review) · [Q1 review](./project/s2-progress.md#december-writing-review)

## 2026-12-09

- Updated G2's Lean implementation, book sections, and surface contract for
  explicit schema forms and opt-in class membership export.
  [S8 phase record](./project/s8-progress.md)

- Completed the final implementation phase. Registered G1, G2, Q2, and V1
  in the public Lean library and Verso book, and recorded their checked
  contracts and examples. [S8 phase record](./project/s8-progress.md)

- Updated S7’s ontology checker and its reasoning references. O1 and
  O2 now decide entailment directly from DSL documents.
  [Phase record](./project/s7-progress.md#entailment-checks) · [Ontology sources](./references/logic-languages.md#ontologies)

- Completed S7 across the project and reference scopes. O1 and O2 now
  check Lean proofs and explicit countermodels for ontology claims.
  [Phase record](./project/s7-progress.md) · [Ontology sources](./references/logic-languages.md#ontologies)

## 2026-12-01

- Added R1 and M1 to the Lean library and Verso book. The [S6 phase record](./project/s6-progress.md)
  connects their executable examples with the updated surface contract and roadmap.

- Moved implementation and writing instructions out of the bundle into self-contained repository skills. The phase records carry chapter evidence between passes.

## 2026-11-30

- Recorded the S5 typed predicate and constructor declarations. Focused checks,
  the full Lean build and the commit hook passed. See the [surface contract](./project/surface-language-specification.md#p1)
  and [phase record](./project/s5-progress.md) at revision `fd2c9ae`.

## 2026-11-29

- Completed the S5 Horn-programming implementation handoff. The [roadmap](./project/roadmap.md),
  [surface specification](./project/surface-language-specification.md#p1),
  and [phase record](./project/s5-progress.md) document declaration roles,
  finite-term proof search, clause evidence, and resource-bounded results.

## 2026-11-29

- Recorded S4 as implementation-complete with D2 stratification and
  per-stratum correctness theorems as formalization follow-up in the
  [roadmap](./project/roadmap.md) and [S4 record](./project/s4-progress.md).
- Recorded Q1 formula checks and formula-defined relation actions in D1/D2,
  and clarified that their evaluations use the current rule closure in the
  [surface specification](./project/surface-language-specification.md#closed-sentence-checks)
  and [S4 record](./project/s4-progress.md).
- Recorded the user's deferred concern about D1 proof complexity, the current
  suspected contributors, and the full program-universe termination account
  in the [S4 project record](./project/s4-progress.md#deferred-review-d1-proof-complexity)
  and [Datalog theory](./theory/datalog.md#scope-of-the-implementation).

## 2026-11-28

- Added the S4 Datalog implementation record and its theory account, linked
  from the [roadmap](./project/roadmap.md) and
  [semantic contract](./project/overview.md#semantic-contracts).
- Simplified the stratified-negation example to use only its asserted
  blockage, and updated the [phase record](./project/s4-progress.md) and
  [Datalog theory](./theory/datalog.md) with the revised query results.

## 2026-11-28

- Moved the [writer’s guide](../.agents/skills/logic-dsl-writing/SKILL.md) from references to project guidance and linked it to the adversarial review loop.

- The [writer](../.agents/skills/logic-dsl-writing/SKILL.md#writing-for-the-html-tutorial) now identifies the passage by location. The reviewer can follow its references in the same checkout.

- Separated implementation and editorial work. The implementer supplies evidence for the maintainer’s notes, the [writer](../.agents/skills/logic-dsl-writing/SKILL.md) drafts from that revision, and a fresh reviewer reads the selected passage.

## 2026-11-27

- Aligned the [Q1 proof section](./project/s2-progress.md#6-when-can-a-binder-move--lawslean)
  with the [semantic equivalence used in the scope law](./theory/conjunctive-queries.md#when-can-an-existential-binder-move).

- Removed the standalone monotonicity treatment from the [Q1 chapter](./project/s2-progress.md)
  and [theory article](./theory/conjunctive-queries.md). The [document example](./project/s2-progress.md#the-chapters-final-program)
  traces how an insertion changes the query result.

- Added a reader-context review to the [tutorial writing guide](../.agents/skills/logic-dsl-writing/SKILL.md)
  and applied it to the introductions in the [Q1 chapter](./project/s2-progress.md).

## 2026-11-26

- Aligned the [Q1 chapter](./project/s2-progress.md) and
  [query notation comparison](./references/query-notation.md) with the
  shared signature and relation-body representation.

- Applied the [tutorial writing guide](../.agents/skills/logic-dsl-writing/SKILL.md#writing-an-increment-in-this-project)
  to the explanations connecting syntax, evaluation, and the scope law in
  [Chapter 2](./project/s2-progress.md).

- Applied the [guidance for teaching recursive types](../.agents/skills/logic-dsl-implementation/SKILL.md#executable-examples-and-proofs)
  in the [Q1 formula walkthrough](./project/s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean).

- Consolidated the [Q1 contract](./project/s2-progress.md#query-contract)
  in the chapter record. The [global surface spec](./project/surface-language-specification.md)
  covers shared conventions across the lineage.

## 2026-11-25

- Linked the implemented [Q1 chapter](./project/s2-progress.md) and
  [surface contract](./project/s2-progress.md#query-contract)
  with the theory of satisfaction, monotonicity, and binding.

- Connected the [S2 proof section](./project/s2-progress.md#6-when-can-a-binder-move--lawslean)
  to the [existential scope law](./theory/conjunctive-queries.md#when-can-an-existential-binder-move).

- Connected the [S2 outline](./project/s2-progress.md) to the
  [theory of conjunctive queries](./theory/conjunctive-queries.md).

- Reviewed the bundle's scope boundaries and links. The project documents
  distinguish language contracts, chapter plans, and executable evidence.
  The reference catalog now excludes retired handoff material and
  superseded notation proposals. Repository instructions point to the
  roadmap for chapter planning and to the writing guide for teaching.

- Connected the [F0 HTML build](../.agents/skills/logic-dsl-implementation/SKILL.md#preparing-a-teaching-module) to the
  [literate renderer comparison](./references/lean.md#literate-tutorial-renderers).

- Aligned the [F0 tutorial](./project/s1-progress.md) and its writing guidance
  with the [interpretation of relations by asserted facts](./theory/finite-relational-instances.md).

- Connected the [S1 document tutorial](./project/s1-progress.md) and its checked
  prefix theorem to the [finite-instance argument](./theory/finite-relational-instances.md#which-facts-hold-at-a-request).

## 2026-11-24

- Connected the [F0 elaboration and semantics tutorial](./project/s1-progress.md)
  and its Lean insertion proof with the [finite-instance account](./theory/finite-relational-instances.md).

## 2026-11-20

- **S1 history.** Removed the old S1 implementation from active design and
  reference guidance. Its provenance is recorded in the project log.
- **Surface-language specification.** Updated the project and reference links
  to the renamed informal specification.
- **Surface design location.** Consolidated the DSL syntax and conventions in
  the [surface-language document](./project/surface-language-specification.md) and updated
  the roadmap and reference links.
- **Logical notation.** Aligned the DSL design, examples, and reference
  comparison on Unicode operators and quantifiers with English aliases.
- **Shared surface core.** Closed the lineage-wide design review and aligned
  the overview, comparison tables, roadmap, and reference guidance with the
  reviewed design.

## 2026-11-19

- **Graph syntax review.** Synchronized the declared triple relation candidate
  and quoted names across the overview, examples, and reference comparisons.
- **Named query review.** Synchronized the candidate name-only request and
  Q1 formula views across the overview, examples, roadmap, and reference guidance.
- **Surface examples.** Collected the candidate programs and real-language
  comparisons in one document. Updated active design guidance to use `def` for
  signatures and definitions.

## 2026-11-18

- **Symbolic graph names.** Synchronized the lineage, roadmap, and reference
  examples with the decision to use simple graph names in the DSL.
- **Shared document decision.** Recorded one sequential DSL document for
  declarations and requests, updated the remaining review questions, and linked
  the Lean sources for custom `do` and reusable item parsing. The possible REPL
  is tracked as an interface option.
- **Many-sorted coverage.** Added Q1S as a planned side branch of Q1 and confined
  general many-sorted variants to that branch. Synchronized the diagram, roadmap,
  reference guidance, and navigation. The scope decision applies to the planned
  lineage. The S1 implementation remains on its preserved reference branch.

## 2026-11-06

- **S1 reference and design-only main**: Preserved the complete current S1
  implementation and syntax at `reference/s1-current-syntax`
  (`1ea0211351586f6d669b35edf112607494945123`), then returned to the pre-S1 main
  source baseline. Added only knowledge changes for independent review: the
  surface-syntax constraints, shared declaration/command document candidate,
  independent formulas and brace-free query form, open scope/embedding questions,
  and suspended many-sortedness question. Retained the supporting source review
  and synchronized overview, roadmap, indexes, and scoped logs. Implementation
  changes remain on hold; the user will launch the reviewer. The OKF/Lean hook,
  whitespace checks, and 78 local documentation links/anchors passed on main.

## 2026-11-05

- **Baseline readiness**: Reviewed the repository for beginning phase-sized
  development. Clean local build, scaffold execution, bundle validation, link
  checks, and workflow/configuration checks passed. The current deliverable is
  the project baseline; implementation of S1 remains future work.

- **Phase boundaries**: Separated conceptual overview material from the coarse
  phase roadmap. Each phase now alternates small planning and coding/proving
  increments, with review and a handoff at its boundary. Updated durable guidance,
  navigation, and references to avoid reinstating a project-wide detailed backlog.

- **Full consistency audit**: Aligned active project descriptions, guidance,
  reading recommendations, workflow references, and source status with the
  language-centered F0/Q1 start. Moved deferred ALC archive provenance out of the
  overview and README into reference metadata; retained historical logs and the
  later planned description-logic branch. Added a durable instruction to audit
  related documents together after scope changes.
- **Verification**: Audited 17 active Markdown files for obsolete plan/API markers;
  checked 65 local links and heading targets across 22 Markdown files. Confirmed
  F0/Q1 at S1 and O1/O2 at S5, the two-file neutral Lean scaffold, and the unchanged
  reference branch. OKF validation, the pre-commit hook (7-job Lean build), and
  whitespace checks passed.

- **Overview cleanup**: Removed the residual standalone ALC case study and
  synchronized incoming theory/reference text with the planned lineage.

- **Deferred ALC**: Preserved surviving ALC scaffolds and design notes on local
  branch `reference/alc-handoff`, removed them from the active library, and made
  the description-logic design a future task independent of archived decisions.
  Synchronized the overview, roadmap, README, and typed-embedding article. The
  original transfer files are absent from the available checkout/history; archive
  provenance distinguishes the surviving scaffold from those missing inputs.

- **Terminology**: Synchronized the approved “logic-based modeling languages”
  umbrella across project scope, operating guidance, references, and the scaffold
  introduction. Clarified specification versus satisfying model in the overview
  and reference assessment.

- **Scope**: Reoriented the project around a lineage of logic, relational, and
  ontology languages, following the user's first PLAI reading. Rewrote project
  scope, diagram, stage contracts, Lean sidenotes, and acceptance-based backlog;
  synchronized durable AGENTS.md guidance, navigation, and reference roles.
- **Research**: Added primary-source comparisons separating query evaluation,
  rule closure, Horn search, bounded model finding, ontology entailment, and graph
  validation. Existing embedding theory remains supporting material; new domain
  articles belong to the corresponding planned language increments.

## 2026-10-26

- **Simplification**: Reduced project/ to an overview and combined roadmap/backlog, plus its index and change log. Updated incoming links and agent guidance.

- **Repository cleanup**: Removed original transfer inputs and their catalog entry from the repository. Retained topic-based theory and project articles with independent navigation and primary-source citations.

- **Knowledge reorganization**: Established DSL-design theory, consolidated implementation planning into project/, digested the transferred design material, and synchronized guidance, references, and research tracking.

- **Tooling**: Linked the reusable global scaffold skill with project tracking and reference resources.
- **Creation**: Initialized the central OKF workspace, scoped navigation, project tracking, article, formalization plan, and reference catalog.
