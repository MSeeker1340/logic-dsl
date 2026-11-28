---
type: Project Plan
title: "Logic DSL Roadmap"
description: "Sets out the tutorial chapters in reading order, their learning outcomes, and the two passes for future development."
tags: ["roadmap", "phases", "logic-languages", "implementation"]
timestamp: 2026-11-28T08:34:00Z
---

# Logic DSL Roadmap

The chapters follow the order in which readers build the languages. Each
chapter starts from what the reader can already explain and do.
[Project overview and lineage](./overview.md#language-lineage)

## Phases

| Phase | Development | What the example should establish |
|---|---|---|
| S1 · [A language for recording facts](./s1-progress.md) | Represent signatures and ground atoms, then give them a surface grammar. | Declare a relation, check an atom before and after inserting it, and report the relation's tuples with labels in signature order. |
| S2 · [Conjunctive queries (Q1)](./s2-progress.md) | Extend ground atoms with variables and build formula trees for conjunction and existential binding. Give those trees a surface notation in relation definitions. | Query the same defined relation before and after adding a fact. Explain the projected answer set at each position and check a closed formula against the visible facts. [Relation definitions](./surface-language-specification.md#facts-and-conjunctive-queries) |
| S3 · Many-sorted facts and queries (Q1S) | Extend Q1 relation signatures with argument sorts. A definition keeps its signature and formula body. | Use the signatures to explain why one join is well-sorted and why another would require a variable to have incompatible sorts. [Sorted signatures](./surface-language-specification.md#q1s) |
| S4 · Datalog (D1, D2) | Add universally quantified rule sentences to the relational vocabulary. Develop positive recursion first, then safe, stratified negation. | Explain a named query result by deriving reachable pairs to a least fixed point, then show how a negated premise tests absence once the relevant lower stratum is complete. [Rules and queries](./surface-language-specification.md#d1-and-d2) |
| S5 · Horn programming (P1) | Extend clause terms with declared constructors. Use unification and goal search to answer a named query. | Trace a substitution back to the clauses that justify it and explain how search order or a resource limit affects which answers are found. [Horn example](./surface-language-specification.md#p1) |
| S6 · Relational modeling (R1, M1) | Give `def` a relation-valued body in R1. In M1, add constraint sentences and a bounded model request. | Evaluate a relation expression over supplied relations, then explain which relations a solver may choose for `#query model for 3;` and what the chosen scope bounds. [Expressions and model finding](./surface-language-specification.md#r1-and-m1) |
| S7 · Description logics (O1, O2) | Develop concept and role declarations and inclusion axioms. Extend the ontology with individual names and assertions. | Explain a `#check` result by showing why the claim holds in every model of the ontology or by giving a countermodel. [Ontology checks](./surface-language-specification.md#o1-and-o2) |
| S8 · Graphs (G1, G2, Q2, V1) | Represent triples with a declared ternary relation and graph-local blank nodes. Use that graph for schema inference, pattern matching, and validation. | Distinguish a triple entailed by the schema, a projected query result that retains duplicate matches, and a `#validate` report identifying assignments that falsify a named predicate. [Graph inference](./surface-language-specification.md#g1-and-g2) · [Querying](./surface-language-specification.md#q2) · [Validation](./surface-language-specification.md#v1) |

## Open questions for later chapters

- **S3.** How are sorts declared, how do constants acquire sorts, and
  when do binders need annotations?
- **S5.** How does P1 distinguish predicate declarations from term
  constructor declarations?
- **S6.** What does the numeric scope in an M1 model request bound?
- **S8.** What is the scope of blank-node declarations, how does G2
  assign schema meanings to property values, and which nodes does V1
  validate?

## Working within a phase

S1 and S2 have completed implementations and published tutorial chapters.
For subsequent work, select the phase with the user. The first pass delivers
the DSL, its checks, and maintainer notes in the phase record. Use a separate
writing pass when the user selects material for the tutorial. Keep the
fragment's formation rules, request behavior and open questions in its record.
[Two-pass workflow](./orchestration.md)
