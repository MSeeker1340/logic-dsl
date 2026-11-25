---
type: Software Reference
title: "OKF and Lean Project Organization"
description: "Records the bundle format, validation tooling, and reusable workflow for integrated theory and Lean development."
tags: ["okf", "workflow", "lean"]
timestamp: 2026-11-25T13:31:35Z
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

The global `lean-okf-project` skill supports Lean projects that develop domain
theory, research, implementation, and tracking together. The
[project overview](../project/overview.md) applies it here: theory develops the
logical systems and their semantics alongside supporting embedding concepts; project documents track language choices,
implementation, and pedagogical proofs; source comments own API-level explanations.

The `okf-open-knowledge-format` skill provides format authoring and validation
instructions. Specialized skills support Lean proofs, tooling, and mathematical
rendering when those procedures are relevant to a task.
