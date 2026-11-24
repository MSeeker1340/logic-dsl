# Logic DSL project

This project develops a lineage of logic-based modeling languages
embedded in Lean. Language constructs, semantics, and reasoning services determine
the progression. Assume no prior Lean metaprogramming experience; introduce needed
techniques gradually as sidenotes serving each language increment, without aiming
for comprehensive metaprogramming coverage.

Teach each increment in the Lean library that implements it. Readers follow
the declarations, proofs, and executable examples in this checkout. Introduce
each project dependency before a teaching module imports it. S1 starts with
the host toolchain alone.

Pedagogical proofs about the underlying logical systems are also a project goal.
Explain relevant Lean proof techniques more briefly, assuming basic tactic-writing
experience, and select them to serve the logical results.

## Project knowledge

- Start at `knowledge/index.md`, then read the relevant scope indexes.
- Consult `knowledge/project/roadmap.md` before selecting work. Explicit user
  direction determines which planned items are active.
- Keep always-on operating guidance here. Keep current phase status, project plans,
  dependency decisions, architecture, theory, and references in the OKF bundle.
- User instructions take precedence over this file, then the bundle. Keep durable
  documentation consistent with accepted user direction.
- After a scope change, audit active guidance, plans, references, examples, and
  incoming links together. Keep superseded decisions and migration history in
  logs or deferred reference metadata.

## Knowledge and writing workflow

- Use the `okf-open-knowledge-format` skill for material bundle changes.
- Use `lean-okf-project` for the integrated project workflow. Theory articles develop
  logic-language and supporting DSL-design concepts in their own terms; the project
  overview records language choices, their lineage, and source organization.
- Write non-log concepts as standalone descriptions of accepted current knowledge.
  Keep chronology, corrections, and rejected approaches in the nearest `log.md`.
- Update the changed concept, its index description when needed, and its scoped log
  together. Record changes spanning scopes in `knowledge/log.md`.
- Keep the roadmap at coarse phase boundaries. Expand only the active phase into
  small plan–code/prove–review loops, refining its mini-plan from findings. Stop
  and hand off at the phase boundary before planning or implementing another phase.
- Select concrete tasks and proof goals during the active phase. Record completion
  using suitable evidence; keep historical task inventories in scoped logs.
- Treat articles as maintained project outputs. Read relevant theory and primary
  sources before revising; distinguish conceptual exposition, planned code,
  executable behavior, and proved results. Record what was actually verified.
- Keep code explanations, declaration APIs, and implementation details in Lean
  source comments. Feed theoretical discoveries back into the relevant articles.
- Maintain topic-based concepts with citations to relevant primary sources.
  Current knowledge and task status belong in the indexed bundle.
- Write a substantive newcomer README after a substantial deliverable stage is
  complete. Maintain existing links during early development.
- Use applicable available skills for specialized procedures. A project-local skill
  should encode a repeatable procedure and link to the bundle for changing facts.

## Lean boundaries

- Preserve the pinned toolchain and evaluate additional dependencies explicitly.
- Keep semantic ASTs and semantics independent of parser/elaborator imports.
- Keep shared frontend utilities independent of particular logics; share only code
  that concrete DSL implementations actually need.
- Follow the overview and phase roadmap for language choices and the
  order in which language constructs and their supporting techniques are introduced.

## DSL identifiers

- Follow the [DSL identifier conventions](knowledge/project/surface-language-specification.md#identifier-conventions)
  when writing DSL code and examples.

## Verification and delivery

- Preserve unrelated edits and reference inputs; keep changes within the task.
- Run focused Lean checks during implementation and `lake build` for module layout
  or dependency changes. Run OKF validation after bundle changes.
- Run `bash .githooks/pre-commit` before handing off a completed round.
- Synchronize the project overview, phase roadmap, and scoped logs with the result.
- Keep commits focused when committing. A commit body may reference scoped logs
  with `Log: knowledge/<scope>/log.md` and identify assistance with an
  `Assisted-by:` trailer.
