---
type: Software Reference
title: "Lean Language and Build Resources"
description: "Collects official resources for language extensions and Lake alongside the local toolchain pin."
tags: ["lean", "metaprogramming", "resources"]
timestamp: 2026-11-06T04:53:18Z
---

# Local authority

The checkout's `lean-toolchain` pins Lean 4.35.0. Consult the installed toolchain
source and compile against that version when resolving API details. The
[dependency policy](../project/overview.md#toolchain-and-verification) records current imports.

# Resources

- [Lean 4.35.0 notation and language extensions](https://lean-lang.org/doc/reference/4.35.0/Notations-and-Macros/)
  explains the extension mechanisms used by embedded DSLs.
- [Term and command elaborators](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Elaborators/)
  explains elaborators and their relationship to Lean expressions.
- [Lake reference](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
  covers library targets, imports, builds, and test drivers.

The latter two links track the current manual. Confirm API details against the
pinned local toolchain before implementation. These resources support the
[source organization](../project/overview.md#source-organization).

- [Macros, quotations, and hygiene](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Macros/)
  supports typed-embedding implementation questions.
- [Extending do-notation](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Extending--do--Notation/)
  is an optional reference if a language eventually requires continuation-aware
  statement elaboration; it is not a scheduled curriculum stage.

# Interactive commands and reporting

The pinned [Lean 4.35.0 interaction reference](https://lean-lang.org/doc/reference/4.35.0/Interacting-with-Lean/)
describes `#` as a convention for interactive commands, and results as
source-associated informational messages in the elaborator's message log.
Declarations are also Lean commands; the prefix is not a separate command category
or a guarantee that the environment is preserved. Lean's `#check` elaborates a
term and reports its type, so a DSL command taking a closed logical formula would
borrow its spelling rather than its operation.

The installed Lean 4.35.0 source, `Lean/Elab/BuiltinCommand.lean`, confirms that
`elabCheckCore` reports through `logInfoAt`. Results can therefore use Lean's
diagnostic reporting path without requiring direct writes to standard output.
An external solver may have separate IO requirements. This source review supports
the [proposed document/request split](../project/overview.md#query-surface-design-status);
no new command frontend or reporting implementation has been tested.
