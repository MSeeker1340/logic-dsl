---
type: Project Plan
title: "Logic DSL Roadmap"
description: "Tracks the language phases, the Q1S side branch, and the plan–code–review cycle within the active phase."
tags: ["roadmap", "phases", "logic-languages", "implementation"]
timestamp: 2026-11-20T07:07:29Z
---

# Purpose and status

The [overview](./overview.md) defines the language lineage, semantic distinctions,
learning approach, and use of real-world examples. This roadmap sets coarse work
boundaries. Detailed choices belong to the mini-plan for the active phase and
are revised as implementation and proofs reveal what is needed.

The lineage-wide surface design review is complete. `main` contains the Lean
scaffold and the reviewed design. Phase selection remains open.

# Phases

Each mini-stage below is a small plan–code loop. These are orientations for the
phase, not exhaustive task lists or fixed implementation contracts. S1 supplies
the initial groundwork; later branch order can follow user priorities and the
capabilities already available. F0, Q1, and the other language labels are local
planning shorthand; source modules and namespaces use descriptive domain names.

| Phase | Focus | Mini plan–code stages | Phase boundary |
|---|---|---|---|
| S1 | Finite facts and conjunctive queries: F0, Q1 | Plan a fact language → implement it; plan queries over those facts → implement and explain them. | A small usable facts-and-queries language with a clear semantic account and [named query results](./overview.md#query-result-metadata). |
| S2 | Rule languages: D1, D2 | Plan positive rules → implement their consequences; plan the negation extension → implement its selected meaning. | A coherent rule-language increment with recursion and an explained negation policy. |
| S3 | Horn-clause programming: P1 | Plan terms and substitution → implement them; plan goal reduction and search → implement a small search example. | A small Horn language whose logical answers and search behavior can be distinguished. |
| S4 | Relational modeling: R1, M1 | Plan relation expressions → implement them; plan constraints over structures → implement a finite-model example. | A usable relational modeling fragment with an explicit scope for its analysis. |
| S5 | Description logics: O1, O2 | Plan concept descriptions → implement their meaning; plan knowledge-base assertions → implement the extension. | A small ontology language with examples and proofs about its interpretations. |
| S6 | Graph knowledge: G1, G2, Q2, V1 | Plan triples with symbolic names → implement them; then plan and implement inference, querying, and validation in separate small increments. | A coherent graph-language phase that distinguishes those services. |

# Q1S side branch

[Q1S](./overview.md#many-sorted-facts-and-queries) is a planned increment after
Q1. It teaches well-sorted facts and queries with the same query constructs. The
main route proceeds directly from Q1 to D1. Schedule Q1S independently of S2.

# Surface design and implementation

The [surface-language specification](./surface-language-specification.md) records the
reviewed forms across the lineage. Each implementation round settles the
detailed grammar, checks, and reasoning contract it needs. Q1 introduces
[notation aliases](./surface-language-specification.md#logical-notation)
with its formula grammar.

Select the next implementation round explicitly and use the reviewed surface
core to develop its mini-plan.

# Working within a phase

Expand only the phase selected for work. Keep its mini-plan short and local to
the next increment; leave later phases at the level above.

1. **Plan:** choose the next language question, a few motivating examples, and the
   semantic or pedagogical result to investigate. Settle only the representation
   and embedding decisions needed for that increment.
2. **Code and prove:** implement the increment, exercise it, and develop selected
   proofs. Introduce Lean mechanisms as those concrete needs arise. Use findings
   to refine the mini-plan before choosing another increment.
3. **Review:** explain the result, compare relevant real-world examples, record
   what was actually verified, and update the affected articles and source
   comments. Repeat the loop within the phase as needed.

A phase can span several work rounds. Its concrete examples, proof goals, checks,
and remaining steps are selected during these loops, rather than preassigned for
all future phases.

# Stop at the phase boundary

At the boundary, verify the implemented scope, run the required project checks,
and synchronize the overview's capability status, this roadmap, and scoped logs.
Hand off the phase's results, limitations, and open questions. Stop there before
planning or implementing the next phase; use the completed work to inform that
later decision.

Optional branches in the overview remain possible directions. Select and plan
one when it becomes relevant, rather than maintaining a speculative backlog for
all of them.
