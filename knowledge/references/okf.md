---
type: Software Reference
title: "OKF and Lean Project Organization"
description: "Records the bundle format, validation tooling, and reusable workflow for integrated theory and Lean development."
tags: ["okf", "workflow", "lean"]
timestamp: 2026-11-28T08:34:00Z
---

# Bundle format and validation

The bundle targets OKF v0.1. Concept files have parseable YAML frontmatter with a
nonempty `type`; scope indexes provide progressive disclosure and scoped logs
record newest-first dated changes. The project manifest lists the concept
types used here and requires a title, description, and timestamp.

Validation uses `okflint` with `knowledge/okf-base.yaml`; CI installs the tested
version 0.3.1. Documentation tooling is separate from Lake dependencies. The
[canonical specification](https://github.com/GoogleCloudPlatform/open-knowledge-format/blob/main/SPEC.md)
is the upstream format reference; a format-version change is an explicit
maintenance decision for this bundle.

# Project workflow

The orchestrator uses `lean-okf-project` and `okf-open-knowledge-format` to
maintain project notes, theory and sources across the two passes. The
[orchestration guide](../project/orchestration.md) describes the handoffs.
Specialized skills support Lean proofs, tooling, and mathematical
rendering when those procedures are relevant to a task.
