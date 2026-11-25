---
type: Project Plan
title: "Logic DSL Roadmap"
description: "Sets out the tutorial chapters in reading order, their learning outcomes, and how to plan and review each chapter."
tags: ["roadmap", "phases", "logic-languages", "implementation"]
timestamp: 2026-11-25T12:29:00Z
---

# Logic DSL Roadmap

The numbered phases are the chapters of a single tutorial. We write them
in the order readers will build the languages. Each chapter starts from what
the reader can already explain and do. For instance, by the end of S1 the
reader can check whether a particular atom has been asserted. S2 begins with
that operation and asks how to find the values that would make it succeed.
[Project overview and lineage](./overview.md#language-lineage)

S1 is complete. Its [progress record](./s1-progress.md) gives
the approved reading order and links to the final executable document.
The [HTML edition](./overview.md#html-tutorial) uses that same source and
reading order.

## Phases

| Phase | Development | What the example should establish |
|---|---|---|
| S1 · Finite relational facts (F0) | Build the F0 module from Lean alone. Represent signatures and ground atoms, then give them a surface grammar. | Declare a relation, check an atom before and after inserting it, and report the relation's tuples with labels in signature order. [Ground facts](./surface-language-specification.md#f0-and-q1) |
| S2 · Conjunctive queries (Q1) | Import F0 in the Q1 module. Extend F0 atoms with variables and build formula trees for conjunction and existential binding. Give those trees a surface notation in named views. | Query the same view before and after adding a fact. Explain the projected answer set at each position and check a closed formula against the visible facts. [Named views](./surface-language-specification.md#f0-and-q1) |
| S3 · Many-sorted facts and queries (Q1S) | Extend Q1 relation signatures with argument sorts. A view keeps its output header and formula. | Use the signatures to explain why one join is well-sorted and why another would require a variable to have incompatible sorts. [Sorted signatures](./surface-language-specification.md#q1s) |
| S4 · Datalog (D1, D2) | Add universally quantified rule sentences to the relational vocabulary. Develop positive recursion first, then safe, stratified negation. | Explain a named query result by deriving reachable pairs to a least fixed point, then show how a negated premise tests absence once the relevant lower stratum is complete. [Rules and queries](./surface-language-specification.md#d1-and-d2) |
| S5 · Horn programming (P1) | Extend clause terms with declared constructors. Use unification and goal search to answer a named query. | Trace a substitution back to the clauses that justify it and explain how search order or a resource limit affects which answers are found. [Horn example](./surface-language-specification.md#p1) |
| S6 · Relational modeling (R1, M1) | Give `def` a relation-valued body in R1. In M1, add constraint sentences and a bounded model request. | Evaluate a relation expression over supplied relations, then explain which relations a solver may choose for `#query model for 3;` and what the chosen scope bounds. [Expressions and model finding](./surface-language-specification.md#r1-and-m1) |
| S7 · Description logics (O1, O2) | Develop concept and role declarations and inclusion axioms. Extend the ontology with individual names and assertions. | Explain a `#check` result by showing why the claim holds in every model of the ontology or by giving a countermodel. [Ontology checks](./surface-language-specification.md#o1-and-o2) |
| S8 · Graphs (G1, G2, Q2, V1) | Represent triples with a declared ternary relation and graph-local blank nodes. Use that graph for schema inference, pattern matching, and validation. | Distinguish a triple entailed by the schema, a projected query result that retains duplicate matches, and a `#validate` report identifying assignments that falsify a named predicate. [Graph inference](./surface-language-specification.md#g1-and-g2) · [Querying](./surface-language-specification.md#q2) · [Validation](./surface-language-specification.md#v1) |

## Working within a phase

1. **Review the chapter outline.** Before writing or revising a teaching
   module, present its proposed reading order to the user. Start with what
   the reader can already build. For each new concept, identify the question
   that motivates it, the construct the reader will implement, and an example
   or proof that uses it. Explain how the result leads to the next step.
   Revise the outline with the user until they approve it.
2. **Build the language in its library module.** Assume ordinary Lean and
   basic tactics. Introduce each modeling concept and Lean metaprogramming
   technique before relying on it, including in headings and examples.
   Establish what a construct must represent, build its abstract syntax,
   then give it a written form. Work out an example by hand so the reader
   can predict what the implementation should do. Include a proof when the logical result merits one. [Tutorial-writing guide](../references/writing-lean-tutorials.md)
3. **Check what the reader has built.** Run the examples through the written
   language and compare their results with the hand calculations. Check the
   proofs and their assumptions. At the chapter boundary, run the project
   checks and record the results and any open questions in the project log.
   Review the chapter with the user before beginning the next.
