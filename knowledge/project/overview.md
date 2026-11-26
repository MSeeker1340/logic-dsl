---
type: Project Overview
title: "Logic DSL Project"
description: "Introduces the project's purpose, the logic behind its language lineage, and how its articles, Lean examples, and proofs fit together."
tags: ["project", "logic-languages", "relational-modeling", "ontologies", "lean"]
timestamp: 2026-11-26T03:58:24Z
---

# Logic DSL Project

This project introduces formal logic by showing how to develop small
domain-specific languages (DSLs) in Lean. Each stage pairs a written account
of a design problem with the definitions, executable examples, and proofs
that let a reader work through it. Readers learn Lean metaprogramming along
the way, as a language construct calls for a new embedding technique.

The DSLs we develop are languages for **logic-based modeling**. An author describes
a domain by naming its objects and relations and writing logical statements
about them. The design problem is deciding what those statements let the
author express and infer. Facts can describe a given arrangement, rules can
derive further facts, and constraints can describe which arrangements are
possible. Developing these capabilities in separate increments lets readers
see what each one contributes.
[Terminology and sources](../references/logic-languages.md#terminology)

## Language lineage

The starting point is a language for recording finite relational facts.
Adding variables and conjunction gives us a language for asking questions
about those facts (Q1). From there, different questions lead to different
branches. To derive consequences recursively, we add rules. To find structures
satisfying constraints, we must also say which relations a solver is free to
choose. The lineage shows where each such decision enters the development.

Each node below is a teaching fragment. Solid arrows add constructs
within a branch. Dotted arrows mark a change of semantics or a comparison.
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
        D2["D2 · Stratified Datalog<br/>safe negation, dependency strata"]
        P1["P1 · Pure Horn / mini-Prolog<br/>compound terms, unification, goal search"]
        D1 -->|"add stratified negation"| D2
        D1 -.->|"extend terms; switch evaluation strategy"| P1
    end
    Q1 -->|"add recursive rule definitions"| D1

    subgraph Modeling["Relational modeling"]
        R1["R1 · Relational algebra<br/>compositional operators, union, difference"]
        M1["M1 · Alloy-style finite models<br/>quantifiers, constraints, closure, bounded search"]
        R1 -->|"add formulas and model-finding commands"| M1
    end
    Q1 -.->|"translate positive query fragment"| R1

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
| Datalog (D1, D2) | Which facts follow from these inputs and rules? | Function-free, range-restricted positive rules yield a least fixed point over a finite ground universe. D2 admits safe negation evaluated by strata. |
| Horn programming (P1) | Which substitutions solve this goal? | Search uses fresh clause variables and unification of finite terms with an occurs-check. Search order affects which answers are found. Reaching a resource limit leaves the goal unresolved. |
| Relational algebra and finite modeling (R1, M1) | What relation does an expression denote? Which structures satisfy these constraints? | R1 evaluates expressions over supplied relations. M1 searches a stated finite scope for a model or a counterexample. |
| Description logics (O1, O2) | What follows from these axioms and assertions? | A consequence holds in every model. Domains are nonempty, can contain unnamed elements, and can interpret distinct individual names as the same element. |
| Graphs and schema inference (G1, G2) | What does a graph assert or entail? | Triples use symbolic names and existentially interpreted graph-local blank nodes. G2 adds consequences licensed by the selected schema rules. |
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

## Developing a fragment

Use the agreed lineage to decide which features belong in each chapter.
Write the tutorial from the point of view of the author and reader designing
the language together. Explain the design choice the implementation makes.
Where another design would also work, explain what each
choice would let the modeler express, check, or discover. For instance,
inferring a relation's arity from its first use saves a declaration. Wanting
to catch a missing argument even on that first use gives us a reason to
declare the positions in advance.

Within a selected phase, each round begins with a question that readers can
answer by hand. People and organizations provide the running examples for
relational queries, and directed graphs provide examples for reachability.
A comparison with a familiar language helps pin down the expected answer.
For instance, comparing a query with SQL requires specifying whether two
matches that produce the same row count once or twice.
[Side-by-side examples](./surface-language-specification.md#surface-examples)

Readers work through the Lean implementation in the project checkout. Each
module uses project imports only from earlier increments in the reading order.
Each fragment opens with its purpose in the lineage. The abstract syntax
identifies its constructs, and the surface grammar shows how an author can
write them.
A small executable checkpoint exercises those definitions before the next
construct extends them. The completed document tests the resulting language.

The [tutorial writing guide](../references/writing-lean-tutorials.md) gives
source conventions for constructing ASTs, presenting examples, and showing
their results.

That expected behavior guides the Lean implementation. Declaring relations
requires a way to recognize their names when reading facts. Adding query
variables requires a way to resolve each occurrence to its binder.
Once a fragment has a Lean representation, ordinary Lean functions can
evaluate queries, compute rule consequences, or search for solutions.
[Embedding and scope](../theory/index.md) · [Lean language resources](../references/lean.md)

Select a tutorial proof when it answers a question about the underlying logic.
A chapter can end with an executable example when that establishes its learning goal.
Running an example shows what the procedure does on a particular input.
A proof can explain why an inference holds under stated assumptions or
establish when the procedure computes the answers specified by the semantics.
The theory articles develop the mathematical arguments, and the Lean source
contains the definitions and proofs. Reviewing them together can expose a
missing assumption in either account. Each round records the examples run and
the claims proved. [Working within a phase](./roadmap.md#working-within-a-phase)

## Lean implementation

### Source organization

Modules are grouped by language family. The parser and elaborator translate
surface forms into a representation that the semantics can interpret directly.
Keeping that representation independent of the frontend lets a proof use the
logic’s definitions without importing syntax extensions.

| Location | Responsibility |
|---|---|
| `LogicDsl/Logics/<Family>/<Language>/` | The fragment's AST, semantics, parser, elaborator, and any execution or example modules |
| Sibling `<Language>.lean` | Public entry point for the fragment |
| `LogicDsl/Core/` | Place for semantic interfaces once multiple implementations need them |
| `LogicDsl/Utilities/` | Logic-independent helpers shared across implementations, including name reading and answer formatting |

<a id="query-result-metadata"></a>

One piece of source information crosses the boundary between elaboration and
reporting. For a named query, the elaborator retains the ordered argument
labels of the relation or view. An evaluator can compute tuples by position,
and the reporter uses those labels to identify the role of each value.
[Query answer notation](./surface-language-specification.md#query-answer-notation)

### Toolchain and verification

The project pins `leanprover/lean4:v4.35.0` and uses Verso 4.35.0 in its
root Lake workspace. A proposed DSL library or solver is assessed against a concrete
fragment's needs, toolchain compatibility, maintenance cost, and any results
that must be trusted. The repository hook `bash .githooks/pre-commit`
validates the knowledge bundle and builds the Lean project. CI runs the same
hook. [Development guidance](../../AGENTS.md)

### HTML tutorial

The [book](../../Book.lean) uses Verso's Manual genre to render the teaching
modules in chapter order. The [roadmap](./roadmap.md) tracks the chapters.

#### Preparing a teaching module

1. After the imports, set `doc.verso` to `true` before the first doc comment.
   This uses native Verso markup and preserves spacing across wrapped prose
   lines. Set `doc.verso.suggestions` to `false` in modules that frequently
   quote DSL text or other literal fragments in inline code.
2. Put the narrative in `/-! ... -/` comments between the Lean commands it
   explains. Use `/-- ... -/` for declaration-specific documentation. Keep
   executable examples as Lean commands in the module. An unlabeled fenced
   block in a doc comment can show a surface-language sketch before the
   parser exists. Put expected results in short source comments next to the
   executable example so they are visible on the page.
3. Define the chapter title and each included module's section title in
   `Book.lean`. Add `{includeLiterate "." Module.Name "Section title" (level := 2)}`
   under the chapter, in reading order. A `#` heading inside a module doc
   comment starts a subsection beneath that module's section title. Use prose
   for transitions between modules so relative checkout paths do not become
   broken links in the rendered book.
   When you introduce a shared utility, explain what it does for the caller
   and tell readers they can skip its definition while following the chapter.
   The unnumbered Utilities appendix includes the original helper modules
   with the same `includeLiterate` command. A tagged reference in the book
   introduction takes readers to the definitions.
4. Run `lake exe generate-book` and preview the output over HTTP. Check that
   the section order, prose spacing, code, and expected results are readable
   in the rendered chapter.

[Build and preview instructions](../../README.md#read-the-book-in-a-browser) ·
[Renderer comparison](../references/lean.md#literate-tutorial-renderers)
