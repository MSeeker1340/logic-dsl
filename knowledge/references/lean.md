---
type: Software Reference
title: "Lean Language and Build Resources"
description: "Collects official resources for language extensions and Lake alongside the local toolchain pin."
tags: ["lean", "metaprogramming", "resources"]
timestamp: 2026-11-20T07:01:23Z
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
  describes custom elements inside Lean `do` blocks. A `DoElemCont` represents
  elaboration of the remaining block. This supports elements that need to control
  the remainder's Lean elaboration context. The DSL document's sequential
  vocabulary and fact context can be carried as ordinary data.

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
the [shared document and command design](../project/surface-language-specification.md#shared-document-and-sequential-context).

# Parsing individual items

Lean 4.35.0's [`Lean.Parser.runParserCategory`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Lean/Parser/Extension.lean)
accepts a category name, an environment containing its parser registrations, and
an input string. It checks that the category consumes the complete input. A
terminal interface can use the same item category as the document grammar and
handle its own input buffering, persistent session context, and result display.
