# Logic DSL project

The primary session is the **orchestrator**. Start at the
[knowledge index](knowledge/index.md) and use the
[orchestrator's workflow](knowledge/project/orchestration.md) to select the
pass and delegate work. The user selects the chapter and when writing begins.
Limit the orchestrator’s edits to `knowledge/`. Delegate implementation and
reader-facing prose to their owners.

A delegated agent follows its assigned role. Only the orchestrator maintains
the knowledge bundle. The reviewer has read-only access and may follow
references beyond the assigned passage.

Preserve unrelated edits and reference inputs. Commit completed units
separately. The [pre-commit hook](.githooks/pre-commit) validates OKF, builds
Lean and regenerates the Verso book. Rely on the hook for OKF validation and
book generation unless diagnosing a failure or the user requests a standalone run.
