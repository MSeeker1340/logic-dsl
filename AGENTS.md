# Logic DSL project

## Working in this repository

- Start at [knowledge/index.md](knowledge/index.md) and follow the relevant
  scope indexes. Consult the [roadmap](knowledge/project/roadmap.md) before
  selecting work. Explicit user direction determines the active chapter.
- Preserve unrelated edits and reference inputs. After a scope change, check
  guidance, plans, references, examples, and incoming links together.
- Use the `lean-okf-project` skill for the integrated project workflow and
  `okf-open-knowledge-format` for material changes to the bundle.

## Where project knowledge belongs

- Keep language choices, architecture, chapter plans, theory, and references
  in the knowledge bundle. Record chronology and superseded decisions in
  the nearest scoped log.
- Update the affected concept, its index entry when needed, and its scoped
  log together. Record cross-scope changes in `knowledge/log.md`.
- Support theory and reference claims with relevant primary sources.
  Distinguish proposed designs, executable behavior, and proved results.
- Keep API and implementation explanations beside the Lean declarations.
  Use the [tutorial writing guide](knowledge/references/writing-lean-tutorials.md)
  for teaching conventions.

## Lean boundaries

- Preserve the pinned toolchain and assess new dependencies explicitly.
- Keep semantic ASTs and semantics independent of parser and elaborator imports.
- Keep shared frontend utilities independent of particular logics. Share code
  when multiple implementations need it.
- Follow the [identifier conventions](knowledge/project/surface-language-specification.md#identifier-conventions)
  in DSL code and examples.

## Verification and delivery

- Run focused Lean checks during implementation and `lake build` for module
  layout or dependency changes.
- The [pre-commit hook](.githooks/pre-commit) validates the bundle, builds the
  Lean project, and regenerates the Verso book on commit.
- Rely on the hook for OKF validation and Verso book generation. Run either
  command manually only to diagnose its failure or when the user explicitly
  requests a standalone run.
- Keep commits focused. Commit bodies may link to scoped logs and include an
  `Assisted-by:` trailer.
