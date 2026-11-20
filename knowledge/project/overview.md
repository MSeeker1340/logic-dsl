---
type: Project Overview
title: "Logic DSL Project"
description: "Defines the language lineage, including the Q1S many-sorted query branch, semantic contracts, and Lean source organization."
tags: ["project", "logic-languages", "relational-modeling", "ontologies", "lean"]
timestamp: 2026-11-20T07:07:29Z
---

# Purpose

This project develops a lineage of logic-based modeling languages embedded in
Lean, studying their expressive constructs, semantics, reasoning procedures, and
pedagogical proofs. Each language answers a modeling or reasoning need that its
predecessors cannot express, or gives a deliberately different meaning to related
notation.
The main outputs are the languages themselves: their constructs, semantic
contracts, implementations, examples, connections to one another, and pedagogical
proofs about their underlying logical systems. Developing these proofs is an
explicit project goal: they should explain why the logics behave as they do and
what follows from their definitions, alongside making the DSLs usable.

Logic-based modeling languages is the project's descriptive umbrella. Its branches
include logic programming, relational querying and specification, and ontology
languages. The organizing questions are what a language can express about a
domain, which structures satisfy those descriptions, and how to compute answers
or establish properties. Knowledge representation and reasoning provides a nearby
research context; the [source catalog](../references/logic-languages.md#terminology)
records this terminology without treating it as a universal classification.

The intended reader knows ordinary Lean but has no prior Lean metaprogramming
experience. Introduce syntax extensions and elaboration from the beginning, in
small sidenotes attached to the construct that needs them. Reuse familiar
mechanisms thereafter. Coverage of Lean's metaprogramming facilities is determined
by the languages we build; it is not a separate curriculum or completion goal.

The proofs likewise provide a route through the parts of Lean's proof system
needed for the logical results. Assume readers can already write basic tactic
proofs, so these explanations are lighter than the metaprogramming introductions.
Explain unfamiliar proof techniques when a result calls for them, with the
underlying logical argument guiding the presentation. Coverage of proof techniques
serves the selected results rather than a comprehensive proof-system syllabus.

The [roadmap](./roadmap.md) sets coarse phases and the plan–code loops within them.
[Language references](../references/logic-languages.md) supply the primary sources;
the [theory articles](../theory/index.md) currently explain supporting embedding,
scope, and static-semantics concepts. Domain articles on queries, rules, models,
and ontologies will grow alongside their implementations. PLAI supplies useful
language-design background; focused logic-language sources guide each branch.

# Language lineage

This is a **pedagogical design lineage**, not a historical genealogy or a total
ordering by expressive power. Node names denote our selected teaching fragments,
not complete implementations of the named systems. Solid arrows add constructs
within a branch. Dotted arrows mark a change of semantic contract or a comparison
whose precise translation must be specified. An arrow does not establish a proved
embedding, shared AST, or module inheritance relationship.

```mermaid
flowchart TD
    F0["F0 · Finite relational facts<br/>signatures, constants, ground atoms"]
    Q1["Q1 · Conjunctive queries<br/>variables, conjunction, projection"]
    F0 -->|"add query patterns"| Q1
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
    F0 -.->|"reuse unary/binary vocabulary; interpret across models"| O1

    subgraph Graphs["Graph knowledge and its uses"]
        G1["G1 · RDF-style graphs<br/>symbolic names, triples, existential blank nodes"]
        G2["G2 · RDFS fragment<br/>subclass, subproperty, domain/range inference"]
        Q2["Q2 · SPARQL BGP + SELECT<br/>triple patterns, solution mappings, bags"]
        V1["V1 · SHACL-style shapes<br/>targets, property constraints, validation reports"]
        G1 -->|"add schema entailment"| G2
        G1 -->|"add graph queries"| Q2
        G1 -->|"add graph validation"| V1
    end
    F0 -.->|"change data model and name semantics"| G1
    Q1 -.->|"adapt query core; change answer multiplicities"| Q2
    D1 -.->|"compare selected materialization rules"| G2
    O2 -.->|"compare inference with validation"| V1
```

The first trunk establishes facts, answers, and recursive consequences. The
branches then expose three further questions: how to search for proofs, how to
find structures satisfying constraints, and how to reason about incompletely
known structures. The graph branch connects representation, querying, inference,
and validation without conflating their jobs. The diagram identifies each node's
new constructs; the [sidenotes below](#lean-sidenotes-along-the-lineage) connect
those constructs to supporting Lean topics.

The labels F0, Q1, and so on are local planning shorthand, not industry-standard
language names. Modules and namespaces use descriptive domain names rather than
these labels.

The [Logic DSL Surface Language Specification](./surface-language-specification.md)
defines the surface language informally across the lineage. It describes the
shared document structure, declarations, binders, notation, and commands, with
examples of how each fragment uses them. It also records the grammar choices
that remain open.

Pure Horn search earns its place because logical consequence and search order
can disagree operationally: an answer may exist while depth-first execution
diverges. The finite-model branch earns its place because relations can describe
unknown structures to be found, rather than only known data to query. These
distinctions follow the [SLD-resolution account](https://book.simply-logical.space/src/text/1_part_i/3.1.html)
and [Alloy's language specification](https://alloytools.org/spec.html).

The main route covers the displayed fragments. Further extensions worth studying
are constraint logic programming, answer-set programming, richer description
logics and OWL profiles, and richer SPARQL patterns. They remain optional branches
to consider after their foundations are developed. Full Prolog, Alloy, RDF/SPARQL,
SHACL, and OWL standards conformance would each be a much larger undertaking.

# Many-sorted facts and queries

Q1S is the planned many-sorted variant of F0/Q1 and the project's dedicated study
of object-language sorting. It keeps facts and conjunctive queries as its
constructs and adds sorts to the vocabulary. A join variable must meet the sort
requirements of all the positions it occupies. These requirements depend on
the signatures and can be checked before examining the facts.

Sorting is independent of adding rules. D1 extends Q1 directly. The lineage
covers general many-sorted variants only in Q1S because facts and queries expose
the difference in well-formedness and variable domains. Each other fragment keeps
the distinctions required by its own semantics, such as the term categories and
position restrictions of RDF triples.

F0/Q1 use one string domain. Q1S specifies which domains variables range over
and how sorts constrain constants and argument positions. The [Q1S examples](./surface-language-specification.md#q1s)
illustrate sorted signatures. The [source assessment](../references/logic-languages.md#sorts-and-static-typing)
provides comparison points in SMT-LIB, Soufflé, and Alloy.

# Lean sidenotes along the lineage

These pairings orient the reader to the embedding questions raised by new
constructs. Choose the concrete mechanisms and examples during the relevant
phase's mini-plan; reuse earlier techniques when they suffice.

| Increment | New construct or design question | Supporting Lean sidenote |
|---|---|---|
| F0 | Facts and declared vocabulary | Introduce syntax categories, generated AST values, and basic elaboration from scratch. |
| Q1 | Query variables, conjunction, and projection | Explain query-local resolution and the boundary between DSL variables and host values. Use a connective alias to introduce syntax macros. |
| Q1S | Sorted signatures and conjunctive queries | Extend vocabulary and variable checks with object-language sorts and conflicting-use diagnostics. |
| D1 | Recursive rule definitions | Extend the rule frontend; distinguish elaboration from ordinary Lean code computing consequences. |
| D2 | Negated premises | Explain contextual checks and diagnostics for the selected rule restrictions. |
| P1 | Compound terms and goal search | Keep object-language substitution and fresh variables separate from Lean metavariables. |
| R1 | Compositional relation operators | Introduce precedence and relation-schema checking as needed. |
| M1 | Quantified constraints | Explain the selected binder representation and its scope obligations. |
| O1 | Recursive concept descriptions | Reuse recursive elaboration; distinguish role restrictions from explicit variable binders. |
| O2 | Individual assertions | Extend vocabulary checking to the knowledge-base constructs. |
| G1 | Symbolic graph names and blank nodes | Explain term categories and graph-local blank-node scope. |
| G2 | Schema inference | Separate frontend checking from inference over represented graph data. |
| Q2 | Triple-pattern queries | Adapt query-variable handling to graph terms and the chosen result semantics. |
| V1 | Shapes and validation | Explain shape elaboration and the relationship between source declarations and validation results. |

# Semantic contracts

In modeling practice, a DSL document may be called a model of a domain. In
model-theoretic exposition, distinguish that specification from a model: a
structure satisfying its statements. A specification can admit many models, and
a query asks a question under the selected semantics. Use these meanings
explicitly when moving between modeling examples and logical results; the
[Alloy introduction](https://alloytools.org/about) illustrates specifications
describing possible structures, while [OWL's semantics](https://www.w3.org/TR/owl2-direct-semantics/#Models)
defines models of ontologies.

Each language states its universe, name and variable rules, allowed constructs,
static checks, meaning, and supported reasoning service. Distinguish a semantic
specification in Lean's `Prop`, an executable procedure, and a proved connection
between them. Compiling a definition establishes none of the latter two by itself.

| Branch | What the user asks | Contract to make explicit |
|---|---|---|
| Facts and conjunctive queries | Which assignments match this database? | Finite active domain, set-valued answers, repeated variables and existentially hidden variables |
| Many-sorted facts and conjunctive queries | Is this join well-sorted, and which assignments match? | Argument-sort compatibility, variable domains, and identity of constants across sorts |
| Datalog | Which facts follow from these rules and inputs? | Function-free, range-restricted rules; least fixed point over a finite ground universe; stratified absence tests only in D2 |
| Pure Horn search | Which substitutions solve this goal? | Finite first-order terms, occurs-check, fresh clause variables, selected goal and search order; resource exhaustion differs from failure |
| Finite modeling | Is there a structure, or counterexample, within these bounds? | Explicit finite scope, interpretation of constraints, and exhaustive search within that scope; no unbounded validity claim |
| Description logics | What holds in every model of this knowledge base? | Nonempty domain, open-world semantics, possibly unnamed elements, and no unique-name assumption |
| RDF/RDFS fragments | What does this graph assert or entail? | Symbolic names, existential blank nodes, and the selected entailment regime |
| Graph queries | Which solution mappings match this graph? | Simple matching by default, bag-valued SELECT results; schema materialization is an explicit input choice |
| Shapes | Does this supplied graph meet these constraints? | Validation domain, explicit inference preprocessing, structured reports of falsifying assignments |

The Datalog boundary is supported by the [Soufflé tutorial](https://souffle-lang.github.io/tutorial)
and its [negation specification](https://souffle-lang.org/datalog-language).
Graph contracts follow the selected parts of [RDF semantics](https://www.w3.org/TR/rdf11-mt/),
[SPARQL query semantics](https://www.w3.org/TR/sparql11-query/#sparqlAlgebra),
and [SHACL validation](https://www.w3.org/TR/shacl/#validation).
Ontology interpretation follows the corresponding constructors in
[OWL 2 Direct Semantics](https://www.w3.org/TR/owl2-direct-semantics/).
These sources justify the distinctions; the exact teaching subsets are project choices.

The graph DSL uses simple symbolic names for resources and properties. Blank
nodes have graph-local identities and are interpreted existentially. In RDF
comparisons, distinct source IRIs can be mapped to distinct symbolic names.
See the [graph examples](./surface-language-specification.md#g1-and-g2).

Use a running people-and-organizations example, with a small directed graph for
reachability. Revisit the same questions across branches. For example, recording
Alice as a person and requiring every person to have a parent has different outcomes:

- A finite database query finds no recorded parent for Alice.
- Datalog cannot invent a parent from an existential rule, which is outside D1.
- An ALC axiom can be satisfied by an unnamed parent. The missing assertion
  alone is consistent with that requirement.
- A finite model finder can supply a parent when the scope and other constraints
  permit one, possibly Alice herself unless that is forbidden.
- A shape requiring a recorded parent reports a violation on the supplied graph
  under the selected preprocessing policy.

Likewise, RDFS domain and range statements infer classifications; they do not
reject a triple whose endpoint lacks a recorded class. Open-world ontology
reasoning and data validation therefore need separate examples and contracts,
as explained in the [OWL primer](https://www.w3.org/TR/owl-primer/)
and the [RDF semantics](https://www.w3.org/TR/rdf11-mt/#rdfs_interpretations).

# Real-world language examples

Use examples from real-world languages to illustrate the pedagogical languages
and locate them in a wider context. Select relevant fragments as the lineage
develops; the selection is open-ended. SQL, MongoDB queries, GraphQL, PDDL, and
ontology languages are possible sources of examples, not an exhaustive list or a
set of external languages to implement.

For each comparison, place a small source-language example alongside an equivalent
pedagogical DSL expression or AST encoding. Explain the shared logical content,
the target lineage node, and any assumptions about the selected fragment. When
needed, describe how source data and results are represented in the target.
Prefer examples that clarify the construct currently being introduced.

Here, a fragment is **covered** when its meaning can in principle be preserved by
elaboration into an existing pedagogical AST, possibly using an encoding. A
dedicated target constructor for every source feature is unnecessary; surface
syntax, implementation difficulty, and the availability of an external frontend
or solver do not determine coverage. State which question or result the encoding
preserves. Distinguish a proposed translation or worked example from a proved
general preservation result, and do not imply coverage of an entire external
language from a selected fragment.

Implementing the real-world languages is out of scope, including their parsers,
elaborators, compatibility layers, and standards conformance. An actual source-to-AST
compiler is not required for an illustrative comparison. The implementation
deliverables remain the pedagogical languages in the lineage. Where a comparison
requires semantics beyond the selected target, explain that boundary; it does
not create a new implementation obligation or automatically extend the roadmap.

# Learning and deliverables

Within the [active phase](./roadmap.md#working-within-a-phase), explain the domain
need for each increment, develop the syntax and meaning,
implement a small usable fragment, and exercise a distinguishing example. Attach
a short Lean sidenote when a new construct introduces an embedding problem.
Sidenotes explain only the needed mechanism, point to source-local examples and
the [Lean references](../references/lean.md), and build on earlier notes.

Develop pedagogical proofs alongside the language constructs. Choose results
that illuminate the underlying logic: semantic equivalences, valid inference
rules, entailments, model and countermodel arguments, or properties of rule
closure. Implementation-correctness results can connect an algorithm to that
meaning, while proofs about the logic also have an explanatory role of their own.
State each result's assumptions and mathematical argument before explaining its
Lean proof. Add concise proof-system sidenotes for the induction, rewriting,
quantifier reasoning, or other techniques the result needs, building on the
reader's existing tactic knowledge.

Ordinary Lean implements substitutions, fixed-point iteration, unification, and
search. Lean elaboration translates and checks DSL input. Object-language
variables remain explicit data; they are not Lean metavariables. Runtime search
continuations and elaboration continuations have different roles. A stage that
needs no new metaprogramming should say so and reuse its existing frontend.

Each substantial stage delivers a language account, commented Lean source,
positive examples, relevant diagnostics, selected pedagogical proofs, and a clear
account of what its executable and proved results establish. Small reference
algorithms and focused logical results are sufficient; production
solver engineering and large theorem inventories are outside the core route.

# Current state

`main` contains the Lean scaffold, verification tooling, and the reviewed
surface-language specification. Implementation awaits selection of a phase
from the [roadmap](./roadmap.md).

# Source organization

| Location | Responsibility |
|---|---|
| `LogicDsl/Core/` | Semantic interfaces shared by actual language implementations |
| `LogicDsl/Frontend/` | Parser/elaborator helpers independent of any particular logic |
| `LogicDsl/Logics/<Family>/<Language>/` | Language-specific `AST`, `Parser`, `Elab`, `Semantics`, and, when needed, execution and example modules |
| Sibling `<Language>.lean` | Public entry point for that language |

These paths describe the intended organization. Create logic families and shared
utilities when their stages establish concrete needs. Semantic ASTs and meanings
remain importable without parser/elaborator modules. Share representations and
algorithms only when concrete fragments warrant them. Choose representations to
suit each language's semantic and computational needs. Cross-language translations
state their assumptions and preservation obligations explicitly.

## Query result metadata

Elaboration preserves the ordered argument labels from a predicate signature
or named view. Keep those labels with the elaborated signature or an associated
result schema. Each named view supplies its own output labels and column
order. See the [named query examples](./surface-language-specification.md#independent-formulas-and-narrow-query-specifications).

The labels describe answer positions. The evaluator can resolve variables to
indices and compute answer rows positionally. The reporting layer pairs those
values with the labels from the queried signature.

# Toolchain and verification

The project pins `leanprover/lean4:v4.35.0` and has no external Lake dependencies.
Preserve that pin. Assess libraries or solver integrations when a concrete language
needs them; record compatibility, maintenance cost, and the scope of any trusted
external result before adoption. None is added by this plan.

Run `bash .githooks/pre-commit` from the repository root to validate OKF and build
Lean. CI uses the same hook and pins `okflint` 0.3.1. Compile affected modules
during implementation; use full builds for module, dependency, and public-interface
changes. Record execution tests and Lean proofs separately. [AGENTS.md](../../AGENTS.md)
contains the durable workflow.
