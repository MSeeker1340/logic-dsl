---
type: Tooling Guide
title: "Orchestrating the two development passes"
description: "Routes work by role and defines what crosses the implementation, writing, and independent review boundaries."
tags: ["workflow", "agents"]
timestamp: 2026-11-28T08:34:00Z
---

# Orchestrating the two development passes

The primary session owns the OKF bundle and task routing. Start with the
[roadmap](./roadmap.md), the user-selected phase, and the relevant scope
indexes. Use `lean-okf-project` for the project workflow and
`okf-open-knowledge-format` for bundle edits. Keep language choices and
implementation evidence in the phase record and semantic accounts in theory.
Support theory and reference claims with relevant primary sources. Update the affected concept, index and
scoped log together, and use the root log for cross-scope changes.
After a change in scope, check incoming links, plans and examples.

## Implementation pass

1. Give the **implementer** the requested behavior or technical question,
   the relevant specification and theory, and the
   [maintainer's assumed background](./overview.md#reader-background).
   Delegate Lean edits, proof work, and checks. Route follow-up questions
   about specific declarations or behavior back to the implementer.
2. Record its handoff in the active phase's OKF record. Bullets or a worked
   example are enough. Capture what the maintainer needs to follow the design,
   where to find it, what worked on a concrete input, what was proved under
   which assumptions, and any unresolved choices. Include the checked revision.
   Keep proposed behavior distinguishable from observed or proved results.
3. Return the implementation result and notes to the user. A chapter can
   finish this pass and proceed to another implementation phase at the user's
   direction. Tutorial outlines, editorial revisions and reader review belong
   to the separately requested writing pass.

## Writing pass

1. Give the **writer** the selected revision, the implementer's notes, the
   reader background, and the preceding published sections. Have the writer
   propose the reading order for the user's review before drafting. Route
   technical questions to the implementer for explanation. Record any needed
   code change for a separately authorized implementation round.
2. After a substantial draft or rewrite, send the **reviewer** a fresh packet.
   Supply the audience, the actual reader-visible lead-in or assigned
   prerequisites, and the selected passage in reading order, including
   headings, code, outputs and captions. Include file/line or section labels.
   Exclude thread history, private notes, the writer's rationale, suggested
   findings, and later material outside the selection.
3. Give the reviewer's concept map to the writer. Have the writer address
   material gaps and check the prose diff against the implementation revision.
   Keep the reader review and any remaining questions with the writing record.
   Return the revised text and review outcome to the user.

## Invoking the roles

The checkout sets the orchestrator's model and effort in the
[project configuration](../../.codex/config.toml). Start a fresh project
session to pick up the defaults. Delegate by the configured role name.
When the client exposes only a generic spawn tool, start a fresh child
(`fork_turns="none"`) and pass the model, effort and developer instructions
from the [implementer](../../.codex/agents/implementer.toml) or
[writer](../../.codex/agents/writer.toml) definition with the task.
Use a specialist's existing thread for follow-ups on the same work.

For independent review, pipe the packet on standard input to
[scripts/review-passage](../../scripts/review-passage) from the checkout. The launcher opens a separate
read-only Codex session in an empty directory with the
[reviewer definition](../../.codex/agents/reviewer.toml) and the
[reader-context-review skill](../../skills/reader-context-review/SKILL.md).
The concept map comes back on standard output. A separate session gives the
reviewer its own filesystem permissions. Ordinary subagents inherit their
parent's sandbox. [Codex subagent configuration](https://developers.openai.com/codex/subagents/)
