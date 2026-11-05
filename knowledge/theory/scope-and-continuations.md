---
type: Theory Article
title: "Scope, Sequential Contexts, and Continuations"
description: "Develops declaration visibility, context threading, continuation-based elaboration, and object-language binding as distinct design questions."
tags: ["scope", "continuations", "binding", "language-design"]
timestamp: 2026-10-26T06:57:50Z
---

# A declaration changes what follows

In a sequential language, a declaration can affect the interpretation of later
statements. A block containing a declaration followed by two uses has a dependency
through its context even if its surface syntax is a flat list.

An explicit traversal makes that dependency visible. It processes a statement in
the current context, determines the context available afterward, and processes the
remaining statements under that context. The specification must say whether names
can be reused, where shadowing applies, and what happens when a block ends.

This approach supplies a direct baseline for understanding scope. Its state and
error behavior are explicit, and its meaning can be compared with other elaboration
strategies over the same examples.

# Elaborating the remainder under an extended context

A continuation represents the remaining computation. A statement elaborator can
extend an environment while elaborating that remainder, so a declaration's scope
coincides with the continuation it encloses. This is useful when later elaboration
must take place under newly introduced bindings, assumptions, or other contextual
information.

Continuation-based elaboration is motivated by this dependency on later work.
A standalone declarative expression can still use an ordinary recursive grammar
and translation within a sequential language. Choosing a continuation mechanism
for statements does not require using it for every sublanguage.

# Vocabulary contexts and variable binders

Declaring a vocabulary symbol and binding an object-language variable are separate
language features. A variable binder determines which occurrences refer to that
binding, how shadowing works, and how expressions behave under renaming and
substitution. Those obligations persist even when an implementation uses a host
language with its own variable mechanism.

Representation choices include named variables, de Bruijn indices, locally nameless
terms, and higher-order approaches. The intended operations and semantic account
should determine the choice. Delegating object-language binding to host binding is
an explicit representation decision, rather than an automatic consequence of
embedding the language.

# Compare mechanisms through their obligations

A useful comparison fixes the language's scope rules and asks how each approach
implements them: explicit context traversal, continuation-based context extension,
or deliberate reuse of host binders. Examples should expose visibility, shadowing,
and errors. The comparison concerns a language-design contract, rather than the
amount of metaprogramming machinery involved.

# Citations

[1] [Lean's extensible statement elaboration](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Extending--do--Notation/)
