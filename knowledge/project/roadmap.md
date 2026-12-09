---
type: Project Plan
title: "Logic DSL Roadmap"
description: "Sets out the tutorial chapters in reading order, their learning outcomes, and the two passes for future development."
tags: ["roadmap", "phases", "logic-languages", "implementation"]
timestamp: 2026-12-09T02:00:00Z
---

# Logic DSL Roadmap

The chapters follow the order in which readers build the languages. Each
chapter starts from what the reader can already explain and do.
[Project overview and lineage](./overview.md#language-lineage)

## Phases

| Phase | Development | What the example should establish |
|---|---|---|
| S1 (complete) · [A language for recording facts](./s1-progress.md) | Represent signatures and ground atoms, then give them a surface grammar. | Declare a relation, check an atom before and after inserting it, and report the relation's tuples with labels in signature order. |
| S2 (complete) · [Conjunctive queries (Q1)](./s2-progress.md) | Q1 extends ground atoms with variables, conjunction, and existential binding. Relation definitions give these formulas a surface notation. | The staffing query returns Alice before the insertion and Alice and Bob afterward. The closed employment check returns true. [Relation definitions](./surface-language-specification.md#facts-and-conjunctive-queries) |
| S3 (complete) · [Many-sorted facts and queries (Q1S)](./s3-progress.md) | Extend Q1 relation signatures with argument sorts. A definition keeps its signature and formula body. | Use the signatures to explain why one join is well-sorted and why another would require a variable to have incompatible sorts. [Sorted signatures](./surface-language-specification.md#q1s) |
| S4 (implementation pass complete; D2 proof follow-up recorded) · Datalog (D1, D2) | Add universally quantified rule sentences to the relational vocabulary. Develop positive recursion first, then safe, stratified negation. | Explain a named query result by deriving reachable pairs to a least fixed point, then show how a negated premise tests absence once the relevant lower stratum is complete. The implementation pass is closed; formal results for stratification and per-stratum closure remain follow-up work. [Rules and queries](./surface-language-specification.md#d1-and-d2) · [Implementation and proof record](./s4-progress.md) |
| S5 (implementation pass complete; writing deferred pending serious rewrite) · [Horn programming (P1)](./s5-progress.md) | Extend clause terms with declared constructors. Use unification and goal search to answer a named query. | Trace a substitution back to the clauses that justify it and explain how search order or a resource limit affects which answers are found. [Horn example](./surface-language-specification.md#p1) · [Implementation and writing-readiness record](./s5-progress.md) |
| S6 (implementation pass complete) · [Relational modeling (R1, M1)](./s6-progress.md) | Implement the classical set-valued algebra in R1 using selection, projection, Cartesian product, union, difference, and renaming. Introduce positive transitive closure as an extension. M1 adds constraint sentences and a bounded model request. | Derive a join from product, selection, and projection. Explain positive closure through its least fixed point. Show which relations the solver may choose for `#query model for 3;` and what the scope bounds. [Expressions and model finding](./surface-language-specification.md#r1-and-m1) |
| S7 (implementation accepted) · [Description logics (O1, O2)](./s7-progress.md) | Develop concept and role declarations and inclusion axioms. Extend the ontology with individual names and assertions. | Explain a `#check` result by showing why the claim holds in every model of the ontology or by giving a countermodel. [Ontology checks](./surface-language-specification.md#o1-and-o2) · [Writing handoff](./s7-progress.md#writing-handoff) |
| S8 · Graphs (G1, G2, Q2, V1) | Represent triples with a declared ternary relation and graph-local blank nodes. Use that graph for schema inference, pattern matching, and validation. | Distinguish a triple entailed by the schema, a projected query result that retains duplicate matches, and a `#validate` report identifying assignments that falsify a named predicate. [Graph inference](./surface-language-specification.md#g1-and-g2) · [Querying](./surface-language-specification.md#q2) · [Validation](./surface-language-specification.md#v1) |

## Open questions for later chapters

- **S4 formalization follow-up.** Prove that `stratify` accepts exactly the
  programs whose dependency graph has no cycle through negation, and prove
  that each stratum computes the least extension closed under its rules when
  lower strata are fixed. D2 negation does not have one global least-fixed-
  point theorem like positive D1; its semantics is the ordered composition of
  these per-stratum closures. This follow-up does not hold up the completed
  S4 implementation pass.
- **S8.** What is the scope of blank-node declarations, how does G2
  assign schema meanings to property values, and which nodes does V1
  validate?

## Working within a phase

S1 and S2 have completed implementations and published tutorial chapters.
For subsequent work, select the phase with the user. The first pass delivers
the DSL, its checks, and maintainer notes in the phase record. Use a separate
writing pass when the user selects material for the tutorial. Keep the
fragment's formation rules, request behavior and open questions in its record.
