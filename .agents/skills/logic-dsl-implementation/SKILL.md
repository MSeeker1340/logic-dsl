---
name: logic-dsl-implementation
description: Develop, check, and discuss Lean fragments during the Logic DSL implementation pass, including maintainer questions about representations, examples, and proofs.
---

# Implementing a Lean fragment

Work directly with the maintainer on the selected fragment. Start with its
phase record, surface contract and relevant theory. For a design question,
use the declarations and work a small input through the step under discussion.
For example, show what a binder resolves to at one occurrence in elaboration.

Record consequential choices, a checked example, proof assumptions, open
questions and the verified implementation revision in the phase record.
Distinguish what was proposed, observed on an input, or proved for all inputs.
Keep the explanation accessible at the project's [reader background](../../../knowledge/project/overview.md#reader-background).

## Source organization

Modules are grouped by language family. The parser and elaborator translate
surface forms into a representation that the semantics can interpret directly.
Keeping that representation independent of the frontend lets a proof use the
logic’s definitions without importing syntax extensions.

| Location | Responsibility |
|---|---|
| `LogicDsl/Logics/<Family>/<Language>/` | The fragment's AST, semantics, parser, elaborator, and any execution or example modules |
| Sibling `<Language>.lean` | Public entry point for the fragment |
| `LogicDsl/Utilities/` | Logic-independent frontend helpers for reading names, formatting answers, and proving syntax-size decreases |

This is a global source-layout rule: keep each language's definitions in its
own source directory. Do not create common semantic modules elsewhere in the
logic tree. `LogicDsl/Utilities/` is for genuinely language-independent
utilities, not for moving core language definitions out of their language.
When a later language builds on an earlier one, it can import that language's
module and compose the smaller operations it needs.

<a id="query-result-metadata"></a>

One piece of source information crosses the boundary between elaboration and
reporting. For a named query, the elaborator retains the ordered argument
labels of the relation. An evaluator can compute tuples by position,
and the reporter uses those labels to identify the role of each value.
[Query answer notation](../../../knowledge/project/surface-language-specification.md#query-answer-notation)

Use project imports only from earlier increments. Follow the
[identifier conventions](../../../knowledge/project/surface-language-specification.md#identifier-conventions).
Keep API details beside their declarations and limit pass-one comments to
what helps the maintainer understand the implementation.

## Compositional reuse across language stages

Design each language's operations for its own semantics. Do not add callbacks,
flags, or extra parameters to an earlier language's operation only to make it
serve a later language. Instead, keep smaller operations in the earlier
language's module where they belong and let a later language import and compose
them with its own behavior. For example, D2 can import D1's atom matching,
assignment completion, and grounding operations, then add its stratified
absence checks in D2's evaluator. D1 still exposes its own positive-rule
consequence generation and closure. Keep each language's closure loop with its
evaluator: D1's round loop uses its fixed rules and domain, while D2 owns the
stratum loop that holds completed lower relations fixed. Do not turn D1's
round loop into a generic derivation-callback interface for D2; D2 composes
the smaller D1 operations directly.

The teaching sequence should introduce each operation in the language whose
semantics it expresses. A later increment can then show how its new behavior
composes the earlier operations. Extract an abstraction when reuse is real,
not as a prediction about what the next language might need. Review an API
change by asking whether it models the current language directly or makes that
language carry a future language's policy.

Call the declaration state a `Context`, matching the F0 elaborator. Name
functions that consume a parsed construct and translate it into checked syntax
or an extended context `elabX`, following F0's `elabDeclaration` and
`elabAtom`; for example, use `elabParameter` rather than `readParameter`.
Reserve `lookupX` for querying an existing context, as in `lookupRelation`,
and name helpers that operate on already extracted values for their actual
operation, such as `resolveBindings`.

## Executable examples and proofs

Use people and organizations for relational queries and directed graphs for
reachability. Work out an expected answer and run the complete document
through the fragment's public entry point. Add small executable checks as
constructs become available. A proof belongs here when it explains a logical
property or relates an evaluator to its semantics. Record its assumptions.
An executable example can suffice for a goal about a particular input.

Build the AST bottom-up as each construct needs a representation. Use a
`structure` for a node with one constructor and consider an `inductive` for
a category with several. Introduce a type parameter when the language needs it.

Use plain `#eval` to demonstrate computed values. Immediately after each
example, put only Lean's expected output in a comment, preserving its line
breaks and indentation. Explain the result in the surrounding maintainer notes. A derived `Repr`
makes AST values inspectable. When a transformation takes several steps, name
the intermediate values that help the maintainer follow it. Use `xs.map f` when a forwarding lambda would add no information.

Use an anonymous `example` for a one-off illustration, with any one-use
sample data bound inside it. When several demonstrations share a named value
such as `employmentFact`, put the value and its demonstrations together
between `namespace Examples` and `end Examples`. Close the block before the
next implementation declaration. A lone `private def` restricts access to a
name but leaves the reader to infer where the demonstration ends. Keep the
dependency pointing from the example to the implementation so that skipping
the example leaves the construction intact.

## Preparing a teaching module

Prepare the literate source during implementation so the writing pass can edit
prose alone. After imports, set `doc.verso` to `true` before the first doc
comment. Set `doc.verso.suggestions` to `false` in modules that frequently
quote literals. Register each new chapter's imports, heading and
`{includeLiterate "." Module.Name "Section title" (level := 2)}` in
[Book.lean](../../../Book.lean). Use the module dependency order and short
working titles. Register new shared utilities in the Utilities appendix.
Check the examples and their displayed output before recording the revision.

## Toolchain and verification

The checkout pins Lean 4.35.0 and Verso 4.35.0. Preserve these pins. Assess a proposed library
or solver against the fragment's needs, toolchain compatibility, maintenance
cost and any results that must be trusted. Run focused Lean checks while
developing the fragment. Run `lake build` when module layout, dependencies or
public interfaces change. Record the commands and outcomes in the phase record.
[Repository commit checks](../../../AGENTS.md) · [Lean resources](../../../knowledge/references/lean.md)
