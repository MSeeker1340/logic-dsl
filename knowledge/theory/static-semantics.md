---
type: Theory Article
title: "Static Semantics and Diagnostic Boundaries"
description: "Explains when grammatical structure suffices and when a DSL needs a declaration context and static checks."
tags: ["static-semantics", "environments", "diagnostics", "dsl-design"]
timestamp: 2026-10-26T06:57:50Z
---

# What a grammar establishes

A grammar describes how expressions are formed. Its categories and an appropriately
sorted AST can exclude missing operands or placing a declaration where an expression
is required. A language with separate relation and concept categories can make many
structural distinctions before any contextual checks occur.

The spelling of an identifier does not establish its declared sort. If both sorts
use identifiers, a parser can accept a name in a relation position without knowing
whether a separate declaration assigned that name to a relation. An open vocabulary
may intentionally accept every name in the syntactic category where it occurs.

# What a context adds

Once the language has declarations, elaboration can consult a context mapping names
to their declared sorts and other information. A conceptual translation now takes
both the parsed expression and a context, producing either a representation or a
source-localized diagnostic.

For example, after declaring `P` as a concept and `r` as a relation, a restriction
using `r` can be checked against that context. An undeclared name, duplicate
declaration, or use of `P` in a relation position is a different error from an
incomplete restriction expression. The context gives the language a place to state
and enforce these rules.

The specification must also determine declaration visibility. Whole-block visibility
and visibility only after a declaration give different languages. The interaction
between context extension and the rest of a block is developed in
[scope and continuations](./scope-and-continuations.md).

# Well-formedness and meaning

Static well-formedness and semantic satisfiability answer different questions.
An expression can be grammatically and contextually valid while expressing a
contradictory constraint. Rejecting it as malformed would combine two distinct
language services: checking whether an expression belongs to the language, and
reasoning about its interpretation.

A language's static phase should state the conditions it actually checks. Further
analyses, such as satisfiability or optimization, can then consume well-formed data
with their own specifications and guarantees.

# Diagnostics follow language boundaries

The parser owns malformed grammatical structure. A host-language escape delegates
its expression grammar and required host type to host elaboration. Contextual DSL
checks own declaration and sort errors. Each diagnostic should identify the
source construct responsible for the failure.

Parser recovery may leave partial structures behind so that tools can continue
processing a file. Subsequent analysis should avoid reporting a cascade of
independent-looking semantic errors caused by that same missing input.

# Citations

[1] [Programming-language design resources](../references/language-design.md)
