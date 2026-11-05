---
type: Theory Article
title: "Designing Embedded Languages"
description: "Develops the distinction between concrete syntax, abstract syntax, elaboration, and meaning in an embedded language."
tags: ["dsl-design", "syntax", "semantics", "language-design"]
timestamp: 2026-11-05T04:55:36Z
---

# A language inside a language

A domain-specific language gives a family of problems a vocabulary and composition
rules suited to that domain. An embedded language shares a host environment, but
its expressions can still have a distinct grammar, representation, and meaning.
The design question is which responsibilities belong to the embedded language and
which facilities it deliberately obtains from the host.

For example, a language for relation patterns can give `r ; s` its own composition
meaning. A host expression that constructs a pattern and an expression written in
the pattern language can produce the same semantic object through different routes.
The embedding boundary determines when those routes meet.

# Concrete form and abstract structure

Concrete syntax makes expressions readable and determines grouping. Parentheses,
precedence, associativity, punctuation, and separators serve that purpose. Abstract
syntax records the language constructs to which meaning is assigned.

If parentheses only select grouping, `(P)` and `P` denote the same abstract expression.
An infix expression becomes a tree whose children already encode its grouping.
A parenthesis constructor would preserve a presentation detail that the semantic
representation does not need. Tools concerned with source rewriting may separately
retain the concrete syntax and its locations.

# Elaboration and interpretation

Elaboration translates surface constructs into a more explicit representation.
For a simple language, each syntactic form determines a constructor and the
recursive translation of its children. This is syntax-directed translation.
Languages with contextual checks also use declaration contexts or inferred
information, as explained in [static semantics](./static-semantics.md).

Interpretation assigns meaning to the resulting abstract expressions. It can be an
execution function, a translation, or a model-theoretic account. Several frontends
can share this representation and interpretation. A convenient surface notation
can therefore evolve without forcing the same change into the language's meaning.

A useful design decomposition is:

```text
concrete language → parsed structure → elaborated representation → interpretation
```

Each step has its own correctness questions. Successful parsing establishes a
syntactic structure; type-correct construction establishes a representation;
semantic preservation and other metatheoretic properties require their own arguments.

# Host language and object language

The object language is the language being represented; the metalanguage is used to
represent and discuss it. A metalanguage quantifier in an interpretation does not
by itself introduce a variable binder into the object language. Likewise, names
in a DSL can denote vocabulary symbols rather than references to host declarations.
These choices determine the responsibilities of [embedding](./typed-embedding.md)
and [scope](./scope-and-continuations.md).

# Citations

[1] [Programming-language design resources](../references/language-design.md)
