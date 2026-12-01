---
type: Software Reference
title: "OKF and Lean Project Organization"
description: "Records the bundle format and its validation tooling."
tags: ["okf", "workflow", "lean"]
timestamp: 2026-12-01T06:02:53Z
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
