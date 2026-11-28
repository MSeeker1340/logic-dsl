---
type: Tooling Guide
title: "Orchestrating the two development passes"
description: "Routes implementation work and guides the orchestrator through each writer–reviewer decision."
tags: ["workflow", "agents"]
timestamp: 2026-11-28T08:58:00Z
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

Give the **writer** the checked implementation revision, maintainer notes,
reader background, and preceding sections. The writer opens with an outline.
Once reviewed, present it to the user for approval before drafting. Send
implementation questions to the implementer for explanation and record
requested code changes for a separate implementation pass.

```mermaid
flowchart TD
    W["Writer finishes a turn"] --> H["Orchestrator sends that version to reviewer"]
    H --> R["Reviewer challenges the text and returns findings"]
    R --> O{"Orchestrator decides"}
    O -->|Revise this passage| W
    O -->|Continue to next passage| W
    O -->|Final passage accepted| F["Deliver text and review outcome"]
```

After **every** writer turn, including an outline, first draft, or revision,
automatically spawn the **reviewer** or resume its thread. Give it the exact
version the writer just finished, the passage location, its lead-in, and the
reader background. The writer waits for the decision before editing again.
The reviewer's adversarial task is to look for a point where the argument
asks more than the reader can yet explain. It follows references and returns
a concept map grounded in the text. If its tools cannot open local files,
send the skill and passage with the assignment and supply any references
it requests. [Reader-context-review skill](../../skills/reader-context-review/SKILL.md)

Arbitrate the findings against the passage, the reader's route and the
checked implementation. If a gap affects understanding or correctness, give
the writer the accepted finding and the reason for revision. If the text
already supplies the prerequisite, cite it when declining the finding.
When the passage is ready, send the writer to the next passage. After the
last passage is accepted, check the prose diff against the implementation
revision and return the text and review outcome to the user.

## Invoking the roles

The checkout sets the orchestrator's model and effort in the
[project configuration](../../.codex/config.toml). Delegate by the configured
role name and reuse its thread for follow-ups. The
[reviewer](../../.codex/agents/reviewer.toml) defines its tool restrictions
and its role as a reader.

If the client exposes a generic spawn tool, start the child with
`fork_turns="none"` and pass the model, effort, and instructions from the
[implementer](../../.codex/agents/implementer.toml),
[writer](../../.codex/agents/writer.toml), or reviewer definition. Include
the reviewer's tool exclusions in its assignment when using this fallback.
