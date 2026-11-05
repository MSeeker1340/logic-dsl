---
type: Research Reference
title: "Programming-Language and DSL Design Resources"
description: "Identifies supplementary language-design and host-extensibility resources for the logic-language lineage."
tags: ["language-design", "dsl", "primary-sources"]
timestamp: 2026-11-05T05:10:30Z
---

# Subject-level foundations

[Programming Languages: Application and Interpretation](https://www.plai.org/), by
Shriram Krishnamurthi, is a programming-languages textbook available from its author's
site. It supplies supporting language-design background for the
[logic-language lineage](../project/overview.md#language-lineage). The
[logic-specific catalog](./logic-languages.md) supplies the primary sources for
queries, rules, finite modeling, and ontologies. The [logic-DSL reading guide](./plai-reading-guide.md)
provides chapter-by-chapter depth and language-driven revisiting triggers for
version 3.2.5, with adaptations for our use of Lean. It distinguishes chapter recommendations
from the project's own implementation and theory claims.

# Host extensibility

[The Lean 4 Theorem Prover and Programming Language](https://lean-lang.org/papers/lean4.pdf),
by Leonardo de Moura and Sebastian Ullrich, describes Lean's extensible architecture
and hygienic macros. It connects general embedding questions to a concrete host.

The [Lean documentation catalog](./lean.md) supplies the implementation references
for syntax, quotations, elaborators, and extensible statements. Use those manuals
for API questions; the [theory articles](../theory/index.md) organize the underlying
language-design questions.

# Research use

The [phase roadmap](../project/roadmap.md) guides the work. Select focused source
assessments while planning each increment in the active phase. Study declarations, variables, quantifiers, or host mechanisms when
the selected construct needs them. Record the sections consulted, the supported
claims, and their consequences for the language contract. Comprehensive coverage
of host extensibility is not a project goal.
