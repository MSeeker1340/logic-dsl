# Logic DSL project

Work directly with the user in the main session. The user selects the chapter
and when writing begins. Follow-up questions stay in the current pass until
the user changes the objective. Load the skill for the selected pass:

- Use [logic-dsl-implementation](.agents/skills/logic-dsl-implementation/SKILL.md)
  to design, implement, check, or explain a fragment.
- Use [logic-dsl-writing](.agents/skills/logic-dsl-writing/SKILL.md)
  to plan, draft, or revise a tutorial. Delegate independent reader review
  to the configured `reviewer` at the checkpoints in the writing skill.

The reader-reviewer is the only project subagent. For a fresh writing thread,
start from the chapter's phase record and checked implementation revision.
Use the [knowledge index](knowledge/index.md) to find project decisions,
theory, references and phase records. The main session maintains the relevant
record, index and scoped log together. Record cross-scope changes in the root log.

Preserve unrelated edits and reference inputs. Commit completed units
separately. The [pre-commit hook](.githooks/pre-commit) validates OKF, builds
Lean and regenerates the Verso book. Rely on the hook for OKF validation and
book generation unless diagnosing a failure or the user requests a standalone run.

For the [browser preview](README.md#read-the-book-in-a-browser), run
`python3 scripts/preview-book.py` or the VS Code **Preview book** task. The
preview serves `_out/html-multi` and reloads when exported files change.
