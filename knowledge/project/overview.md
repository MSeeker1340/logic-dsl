---
type: Project Overview
title: "Logic DSL Project"
description: "Defines the book’s scope, language lineage, reader prerequisites, and role of worked examples."
tags: ["project", "logic-languages", "relational-modeling", "ontologies", "lean"]
timestamp: 2026-12-10T02:12:32Z
---

# Logic DSL Project

The book develops the syntax, semantics, and reasoning procedures of
selected logical formalisms by implementing them as small languages in
Lean. Each fragment gives a precise account of what its expressions mean
and what constitutes an answer to a query or check. Comparing fragments
shows how a change in the language changes the reasoning it supports.

The shared subject is **logic-based modeling**. A vocabulary names the
objects and relations of interest. Facts assert what holds, rules specify
what can be derived, and constraints restrict the interpretations that
count as models. The implementations make these distinctions executable.
[Terminology and sources](../references/logic-languages.md#terminology)

## Language lineage

The starting point is a language for recording finite relational facts.
Adding variables and conjunction gives us a language for asking questions
about those facts (Q1). From there, different questions lead to different
branches. To derive consequences recursively, we add rules. To find structures
satisfying constraints, we must also say which relations a solver is free to
choose. The lineage shows where each such decision enters the development.

Each node below labels an implementation and teaching stage. Solid arrows
add constructs within a branch. Dotted arrows mark a change of semantics or
a comparison.
The common notation and the forms available in each fragment are defined in
the [Logic DSL Surface Language Specification](./surface-language-specification.md).

```mermaid
flowchart TD
    Facts["Finite relational facts<br/>signatures, constants, ground atoms"]
    Q1["Q1 · Conjunctive queries<br/>variables, conjunction, projection"]
    Facts -->|"add query patterns"| Q1
    Q1S["Q1S · Many-sorted facts and queries<br/>argument sorts and well-sorted joins"]
    Q1 -.->|"add a sort discipline"| Q1S

    subgraph Rules["Rules and logic programming"]
        D1["D1 · Positive Datalog<br/>rules, recursion, least fixed point"]
        D2["D2 · Stratified Datalog<br/>negation, dependency strata"]
        P1["P1 · Pure Horn / mini-Prolog<br/>compound terms, unification, goal search"]
        D1 -->|"add stratified negation"| D2
        D1 -.->|"extend terms; switch evaluation strategy"| P1
    end
    Q1 -->|"add recursive rule definitions"| D1

    subgraph Modeling["Relational modeling"]
        R1["R1 · Classical relational algebra in Lean<br/>selection, projection, product, union, difference, renaming<br/>extension: positive transitive closure"]
        M1["M1 · Alloy-style finite models<br/>quantifiers, constraints, bounded search"]
        R1 -->|"add formulas and model-finding commands"| M1
    end
    Q1 -.->|"express conjunctive queries with relational operations"| R1

    subgraph Ontologies["Description logics"]
        O1["O1 · ALC terminology<br/>Boolean concepts, role restrictions, TBox"]
        O2["O2 · ALC knowledge bases<br/>individuals, concept and role assertions"]
        O1 -->|"add ABox assertions"| O2
    end
    Facts -.->|"reuse unary/binary vocabulary; interpret across models"| O1

    subgraph Graphs["Graph knowledge and its uses"]
        G1["G1 · RDF-style graphs<br/>symbolic names, triples, existential blank nodes"]
        G2["G2 · RDFS fragment<br/>subclass, subproperty, domain/range inference"]
        Q2["Q2 · SPARQL BGP + SELECT<br/>triple patterns, solution mappings, bags"]
        V1["V1 · SHACL-style shapes<br/>targets, property constraints, validation reports"]
        G1 -->|"add schema entailment"| G2
        G1 -->|"add graph queries"| Q2
        G1 -->|"add graph validation"| V1
    end
    Facts -.->|"change data model and name semantics"| G1
    Q1 -.->|"adapt query core; change answer multiplicities"| Q2
    D1 -.->|"compare selected materialization rules"| G2
    O2 -.->|"compare inference with validation"| V1
```

<a id="many-sorted-facts-and-queries"></a>

Two paths out of Q1 illustrate how to read the diagram. The path to positive
Datalog (D1) keeps the facts and adds rules for deriving new ones. The path
to Q1S keeps the query language and adds sorts to relation signatures, so a
join can be checked for compatible argument sorts before it runs. D1 can be
developed directly from Q1 because recursion is independent of that sort
discipline. [Sorted signature examples](./surface-language-specification.md#q1s)

R1 develops classical relational algebra over finite, set-valued relations.
Product, selection, and projection express a join as a sequence of
operations on relations. After the classical core, R1 introduces positive
transitive closure for reachability. M1 uses these expressions in constraints
and searches for interpretations of the primitive relations.
[Relational modeling roadmap](./roadmap.md#phases)

The branches also provide points of comparison. Starting with the same graph,
one can ask which triples follow from a schema, which variable assignments
match a pattern, or which nodes violate a constraint. Holding the graph fixed
makes the difference between inference, querying, and validation easier to see.
The diagram bounds each comparison by the fragment being studied. Constraint
logic programming and answer-set programming would extend the study of rules.
Richer description logics, OWL profiles, and further SPARQL patterns are
likewise possible extensions of the ontology and graph branches.

### Shared surface language

To keep the notation familiar across branches, the fragments use the same
document structure. In a `dsl { … }` document, `def` introduces vocabulary.
Facts, rules, and constraints are written as sentences. Each item can refer
to the context built by the preceding items, and a request reports a result
from the context at its position. The surface specification defines the
declarations, binders, and notation that each fragment admits.
[Shared surface core](./surface-language-specification.md#shared-surface-core) ·
[Open language choices](./surface-language-specification.md#open-language-choices)

### Semantic contracts

What a request asks of that context depends on the meaning of the fragment.
For instance, checking a ground atom asks whether its tuple belongs to
the relation determined by the supplied facts. Checking an ontology consequence asks whether the
sentence holds in every *model*, a structure satisfying the ontology's axioms.
These questions require different reasoning procedures even when both requests
are written with `#check`.

| Fragment | Question | Meaning of the result |
|---|---|---|
| Conjunctive queries (Q1, Q1S) | Which assignments match these facts? | Answers form a set over the finite active domain. Repeated variables require the same value, and existential witnesses can be omitted from the output. In Q1S, argument sorts constrain assignments. |
| Datalog (D1, D2) | Which facts follow from these inputs and rules? | Function-free positive rules yield a least fixed point over the finite domain of input and rule constants. D2 admits stratified negation. [Semantics](../theory/datalog.md) · [Implementation](./s4-progress.md) |
| Horn programming (P1) | Which substitutions solve this goal? | Search uses fresh clause variables and unification of finite terms with an occurs-check. Search order affects which answers are found. Reaching a resource limit leaves the goal unresolved. |
| Relational algebra and finite modeling (R1, M1) | What relation does an expression denote? Which structures satisfy these constraints? | R1 evaluates classical relational algebra over supplied relations and adds positive closure as an extension. M1 searches for a satisfying model within an upper bound on the size of the shared domain. [Implementation](./s6-progress.md) |
| Description logics (O1, O2) | What follows from these axioms and assertions? | A consequence holds in every model. Domains are nonempty, can contain unnamed elements, and can interpret distinct individual names as the same element. [Implementation](./s7-progress.md) |
| Graphs and schema inference (G1, G2) | What does a graph assert or entail? | Triples use symbolic names and existentially interpreted graph-local blank nodes. G2 adds schema statements and class memberships with their own syntax and computes their consequences. [Implementation](./s8-progress.md) |
| Graph queries (Q2) | Which mappings match this graph pattern? | Simple matching yields bag-valued results. Projection retains multiplicities. A query can take a materialized graph as its input. |
| Validation (V1) | Which assignments violate a constraint on the supplied graph? | The report identifies assignments falsifying a named predicate in the validation domain. Any inference preprocessing is explicit. |

The source catalog identifies the parts of Datalog, Prolog, Alloy, description
logics, and the RDF family that motivate these contracts.
[Language sources](../references/logic-languages.md)

## Reader background

The tutorial assumes ordinary Lean programming and basic tactics, including
the ability to read a monadic `do` block that can fail. Readers are familiar
with informal logical reasoning, including conjunction and quantification.
The chapters introduce formal notation and concepts such as variable
assignments, binding scope, and satisfaction as the implementations need them.
They also introduce Lean syntax extensions, elaboration, and macros at their
first use.

Write for Lean programmers who want to understand these formalisms well
enough to implement them and reason about their behavior. Introduce a
concept directly through its definition and its role in the language.
In the example sections, instantiate the definition, calculate an answer,
or vary an input to expose a semantic distinction.
