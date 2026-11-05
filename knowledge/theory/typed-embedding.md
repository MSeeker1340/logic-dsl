---
type: Theory Article
title: "Quotation and Typed Embedding"
description: "Explains quotation, structural splicing, host-language boundaries, and name ownership in embedded languages."
tags: ["quotation", "antiquotation", "embedding", "binding"]
timestamp: 2026-11-05T04:50:44Z
---

# Constructing an object-language expression

Quotation gives a language's expressions a concrete form inside another language.
Antiquotation identifies places where a surrounding computation supplies part of
the quoted object. The central design question is what the supplied part represents:
source text, a syntax tree, a semantic value, or another intermediate representation.

These choices have different contracts. Textual substitution inserts characters
that must be parsed again. Structural splicing inserts an already represented
component. Typed splicing additionally requires that component to have the sort
expected at the insertion point, such as an expression rather than a declaration.

# An explicit boundary

Suppose a DSL contains a bare name `C`, and its host context also has a value called
`C`. The language can consistently interpret the bare name as its own vocabulary
symbol, with an explicit splice marking the use of the host value. That design
keeps ordinary DSL names stable when host declarations are added or renamed.

A splice is a controlled return to the host's expression language. The host checks
its own expression and the required result type; the surrounding DSL determines
which sort of component is admissible there. A splice in a relation position and
one in a proposition position can therefore have different expected types.

Concrete spellings and expected sorts instantiate this general mechanism. Each
language chooses its embedding boundaries to match its constructs and intended
interaction with the host.

# Syntax, values, and generated terms

A syntax quotation constructs a representation of source structure. An embedding
that accepts a host value can instead generate a host term that evaluates to an
object-language AST. The syntax being inspected, the generated host term, and the
object-language value that term denotes occupy distinct representational levels.
Keeping the levels explicit prevents accidentally treating a host variable lookup
as object-language name resolution, or a syntax node as an interpreted value.

# Names and binding

Hygiene addresses unintended capture when syntax transformations introduce or move
host-language identifiers. An object language with its own binders still needs its
own account of binding, shadowing, and substitution. Host hygiene does not select
that representation automatically. The design must specify which language owns
each name and binding occurrence; [scope design](./scope-and-continuations.md)
then determines how those names are resolved.

# Citations

[1] [Lean macro and quotation reference](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Macros/)
