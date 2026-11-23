---
type: Project Plan
title: "Logic DSL Roadmap"
description: "Sets out the development phases, their logical outcomes, and the plan–code–review cycle within a selected phase."
tags: ["roadmap", "phases", "logic-languages", "implementation"]
timestamp: 2026-11-20T09:32:57Z
---

# Logic DSL Roadmap

Each phase develops part of the language lineage in the overview. Its boundary
is a logical question that readers can answer using the fragment they have
built. The Lean project is at the scaffold stage and awaits phase selection.
[Project overview and lineage](./overview.md#language-lineage)

## Phases

S1 establishes the document that later fragments extend. In the shared
`dsl { … }` syntax, items end with semicolons. A `def` introduces vocabulary,
and a bare sentence adds a fact, rule, or constraint. A request observes the
context at its position and leaves that context available to the next item.
Each phase uses the forms its fragment admits and explains what a request
means there. The reference for syntax, identifier conventions, logical
notation, and worked comparisons is the
[Logic DSL Surface Language Specification](./surface-language-specification.md).

| Phase | Development | What the example should establish |
|---|---|---|
| S1 · Facts and queries (F0, Q1) | Start with declared relations and ground facts. Add named conjunctive views whose headers bind the output variables and whose existential quantifiers bind the witnesses. | Query the same view before and after adding a fact. Explain the set of answers at each position, the output labels in signature order, and how `#check` evaluates a closed formula against the visible facts. [F0/Q1 document](./surface-language-specification.md#f0-and-q1) |
| S1 extension · Many-sorted facts and queries (Q1S) | Extend Q1 relation signatures with argument sorts. A view keeps its output header and formula. | Use the signatures to explain why one join is well-sorted and why another would require a variable to have incompatible sorts. [Sorted signatures](./surface-language-specification.md#q1s) |
| S2 · Datalog (D1, D2) | Add universally quantified rule sentences to the relational vocabulary. Develop positive recursion first, then safe, stratified negation. | Explain a named query result by deriving reachable pairs to a least fixed point, then show how a negated premise tests absence once the relevant lower stratum is complete. [Rules and queries](./surface-language-specification.md#d1-and-d2) |
| S3 · Horn programming (P1) | Extend clause terms with declared constructors. Use unification and goal search to answer a named query. | Trace a substitution back to the clauses that justify it and explain how search order or a resource limit affects which answers are found. [Horn example](./surface-language-specification.md#p1) |
| S4 · Relational modeling (R1, M1) | Give `def` a relation-valued body in R1. In M1, add constraint sentences and a bounded model request. | Evaluate a relation expression over supplied relations, then explain which relations a solver may choose for `#query model for 3;` and what the chosen scope bounds. [Expressions and model finding](./surface-language-specification.md#r1-and-m1) |
| S5 · Description logics (O1, O2) | Develop concept and role declarations and inclusion axioms. Extend the ontology with individual names and assertions. | Explain a `#check` result by showing why the claim holds in every model of the ontology or by giving a countermodel. [Ontology checks](./surface-language-specification.md#o1-and-o2) |
| S6 · Graphs (G1, G2, Q2, V1) | Represent triples with a declared ternary relation and graph-local blank nodes. Use that graph for schema inference, pattern matching, and validation. | Distinguish a triple entailed by the schema, a projected query result that retains duplicate matches, and a `#validate` report identifying assignments that falsify a named predicate. [Graph inference](./surface-language-specification.md#g1-and-g2) · [Querying](./surface-language-specification.md#q2) · [Validation](./surface-language-specification.md#v1) |

S1 reaches its boundary at Q1. From there, Q1S and D1 can be scheduled
independently. Later branches can be selected as their prerequisites and
user priorities allow.

## Working within a phase

Expand only the phase the user selects. Within it, each round follows one
modeling question from the written DSL through its meaning to an example or
proof a reader can work through.

1. **Plan the increment.** Choose a question, work out the expected answer by
   hand, and identify the surface forms and semantic contract it uses. Resolve
   an open design choice when the increment depends on it. For instance, S1
   needs a Lean embedding for the document, while M1 determines what its
   numeric scope measures. [Choices for implementation rounds](./surface-language-specification.md#choices-for-implementation-rounds)
2. **Implement and explain it.** Exercise the example through the surface DSL.
   Introduce Lean techniques as the construct needs them. In Q1, conjunction
   and existential quantification introduce their Unicode and English spellings,
   and expanding `and` to `∧` supplies the first syntax macro. Develop selected
   proofs from the fragment's semantics. [Logical notation](./surface-language-specification.md#logical-notation)
3. **Review the result.** Compare the observed answer with the hand calculation
   and the corresponding real-language example. Record what the example
   demonstrates and what the proofs establish. Use the findings to refine the
   articles, source comments, and next increment within the phase.

At the phase boundary, verify the implemented scope, run the project checks,
and update the overview, roadmap, and scoped logs. Hand off the results,
limitations, and open questions. Work on another phase or optional branch
begins with a new selection.
