---
type: Project Overview
title: "Logic DSL Project"
description: "Defines the language lineage, surface-syntax decisions and open questions, and source organization for logic DSLs embedded in Lean."
tags: ["project", "logic-languages", "relational-modeling", "ontologies", "lean"]
timestamp: 2026-11-06T04:53:18Z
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
        G1["G1 · RDF fragment<br/>IRIs, triples, existential blank nodes"]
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

Progression should apply to the surface language as well as to the represented
constructs. Preserve familiar grammatical structure when a later variant adds
expressions or declarations. The
[surface design review](#query-surface-design-status) separates a formula language,
context-building declarations, and commands that consume formulas or query
specifications. This is a design criterion, not a claim that the branches already
share an AST or have identical semantics.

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

# Sorts and typing as a candidate extension

**Status: suspended for overview-level review.** No many-sorted or typed extension,
lineage placement, or concrete sort syntax has been selected. The initial relational
candidate uses one string domain. Names in `relation Works(person, organization);`
label argument positions; they do not declare variables or sorts. Lean types used
to represent an AST do not themselves supply an object-language sorting discipline.

The displayed lineage has no explicit many-sorted increment. The open question is
whether this warrants a separate teaching increment, a shared discipline introduced
at an appropriate point, or continued deferral. That choice could affect relation
signatures, constant declarations, and variable-binder notation. Named positions
leave a place to describe arguments but do not settle any of those choices.

The [source assessment](../references/logic-languages.md#sorts-and-static-typing)
retains SMT-LIB, Soufflé, and Alloy as different comparison points. They do not
establish that one of their sorting disciplines should be adopted. Review this
question with the whole lineage and its pedagogical goals before selecting syntax
or implementation work; no new phase is activated by recording it.

# Lean sidenotes along the lineage

These pairings orient the reader to the embedding questions raised by new
constructs. Choose the concrete mechanisms and examples during the relevant
phase's mini-plan; reuse earlier techniques when they suffice.

| Increment | New construct or design question | Supporting Lean sidenote |
|---|---|---|
| F0 | Facts and declared vocabulary | Introduce syntax categories, generated AST values, and basic elaboration from scratch. |
| Q1 | Query variables and projection | Explain query-local name resolution and the boundary between DSL variables and host values. |
| D1 | Recursive rule definitions | Extend the rule frontend; distinguish elaboration from ordinary Lean code computing consequences. |
| D2 | Negated premises | Explain contextual checks and diagnostics for the selected rule restrictions. |
| P1 | Compound terms and goal search | Keep object-language substitution and fresh variables separate from Lean metavariables. |
| R1 | Compositional relation operators | Introduce precedence and relation-schema checking as needed. |
| M1 | Quantified constraints | Explain the selected binder representation and its scope obligations. |
| O1 | Recursive concept descriptions | Reuse recursive elaboration; distinguish role restrictions from explicit variable binders. |
| O2 | Individual assertions | Extend vocabulary checking to the knowledge-base constructs. |
| G1 | Graph terms and blank nodes | Explain term categories and graph-local name handling. |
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
| Datalog | Which facts follow from these rules and inputs? | Function-free, range-restricted rules; least fixed point over a finite ground universe; stratified absence tests only in D2 |
| Pure Horn search | Which substitutions solve this goal? | Finite first-order terms, occurs-check, fresh clause variables, selected goal and search order; resource exhaustion differs from failure |
| Finite modeling | Is there a structure, or counterexample, within these bounds? | Explicit finite scope, interpretation of constraints, and exhaustive search within that scope; no unbounded validity claim |
| Description logics | What holds in every model of this knowledge base? | Nonempty domain, open-world semantics, possibly unnamed elements, and no unique-name assumption |
| RDF/RDFS fragments | What does this graph assert or entail? | Graph terms, existential blank nodes, and the selected entailment regime |
| Graph queries | Which solution mappings match this graph? | Simple matching by default, bag-valued SELECT results; schema materialization is an explicit input choice |
| Shapes | Does this supplied graph meet these constraints? | Selected targets and constraints, explicit inference preprocessing, structured validation results |

The Datalog boundary is supported by the [Soufflé tutorial](https://souffle-lang.github.io/tutorial)
and its [negation specification](https://souffle-lang.org/datalog-language).
Graph contracts follow the selected parts of [RDF semantics](https://www.w3.org/TR/rdf11-mt/),
[SPARQL query semantics](https://www.w3.org/TR/sparql11-query/#sparqlAlgebra),
and [SHACL validation](https://www.w3.org/TR/shacl/#validation).
Ontology interpretation follows the corresponding constructors in
[OWL 2 Direct Semantics](https://www.w3.org/TR/owl2-direct-semantics/).
These sources justify the distinctions; the exact teaching subsets are project choices.

Use a running people-and-organizations example, with a small directed graph for
reachability. Revisit the same questions across branches. For example, knowing
`Person(alice)` and requiring every person to have a parent has different outcomes:

- A finite database query finds no recorded parent for Alice.
- Datalog cannot invent a parent from an existential rule, which is outside D1.
- An ALC axiom `Person ⊑ ∃ hasParent.Person` can be satisfied by an unnamed parent;
  the missing assertion alone is not an inconsistency.
- A finite model finder can supply a parent when the scope and other constraints
  permit one, possibly Alice herself unless that is forbidden.
- A shape requiring a recorded `hasParent` value reports a violation on the
  supplied graph, under the selected preprocessing policy.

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

Declaration visibility must follow the selected document design. The interleaved
declaration/command candidate raises a sequential-context question, recorded in the
[surface review](#query-surface-design-status), rather than requiring a host API
for its own sake. Vocabulary visibility and object-language variable binding are
separate scope questions. Introduce additional host mechanisms when the language
requires them.

Each substantial stage delivers a language account, commented Lean source,
positive examples, relevant diagnostics, selected pedagogical proofs, and a clear
account of what its executable and proved results establish. Small reference
algorithms and focused logical results are sufficient; production
solver engineering and large theorem inventories are outside the core route.

# Query surface design status

## Review scope and settled constraints

The current work is a design review in the context of the entire lineage. The
overview records agreed constraints and the current candidate separately from
questions that still need a decision. Examples in this section are schematic,
not executable Lean syntax. Implementation changes are suspended pending review.

- Use curly braces for general document/block grouping and semicolons for
  statement termination. Their C-family familiarity is acceptable.
- Drop the unexplained `!` suffix from custom DSL entry forms.
- Declare relation signatures with named positions, for example
  `relation Works(person, organization);`. Position names describe roles; no sort
  annotations or sorting discipline have been selected.
- Keep signatures, facts, and later definitions in a common context container.
  Their distinct AST roles do not require separate surface blocks. A container
  including declarations must not be called `facts`.
- Put ordered answer variables in a query header and make hidden-variable
  quantification explicit. A `?` marker or omission from the output does not
  replace an object-language existential binder in the canonical notation.
- Expose the logical constructs being taught. Both explicit conjunction and a
  clearly specified implicitly conjunctive formula block can serve that goal;
  familiar punctuation alone does not establish pedagogical quality.
- Evaluate syntax by how it can grow along the lineage. Keep the output/formula
  boundary stable while allowing the permitted terms, formulas, and contextual
  definitions to grow.

These are project design choices. The [textbook and language comparison](../references/query-notation.md)
establishes several legitimate teaching presentations, including calculus,
rules/tableaux, and Alloy's explicitly quantified constraint blocks. It supplies
no comparative learning-outcome evidence and does not make a particular custom
wrapper an industry standard.

## Current candidate: declarations and commands in one document

The candidate under review uses a single `dsl { … }` document containing both
context-building declarations and `#`-prefixed commands. Declarations add schema,
facts, rules, or definitions to the program context. Commands consume the available
context and report results while preserving the surrounding program context.
This allows an author/add/query/add/query workflow without conflating those item
forms. The command names currently proposed are `#query` and `#check`.

```text
dsl {
  relation Works(person, organization);
  relation Located(organization, country);

  Works("alice", "lab");
  Located("lab", "nz");

  #query (person) exists organization,
    Works(person, organization) ∧ Located(organization, "nz");

  #check exists person, Works(person, "lab");

  Works("bob", "lab");
  #query (person) Works(person, "lab");
}
```

There is no required brace pair after `#query`. Its keyword identifies the command,
the parenthesized output tuple delimits the header, and the semicolon terminates
the command. The candidate grammar is `#query (outputVariables) formula;`, parallel
to `#check formula;`. A separator such as `|` between the tuple and formula is an
optional readability choice still open to review. Formula-internal grouping is a
separate question from adding a mandatory command-body block.

This borrows Lean's visible interactive-command convention. Lean itself also calls
declarations commands; its `#` prefix does not enforce context preservation. The
DSL's proposed preservation rule is therefore an explicit project contract.
Lean's message log can report source-associated results without requiring direct
console IO; the [Lean reference assessment](../references/lean.md#interactive-commands-and-reporting)
records that distinction. The operation intended by the proposed DSL `#check`
must be specified separately from Lean's type-reporting command of the same name.

## Independent formulas and narrow query specifications

Formula syntax is an independent category with its own connectives, grouping, and
variable binders. Each consuming construct refers to that shared grammar. A
formula occurrence may be nested in a command's syntax tree without the command
defining a private formula language. At the AST boundary, command wrappers and
query output specifications are distinct from the logical `Formula` representation.
This is a conceptual decomposition, not a selected universal AST for all branches.

A narrow query specification consists of an ordered output tuple and a formula.
The header binds the output variables over that formula; explicit quantifiers
bind hidden variables. The proposed `#check` instead accepts a closed formula,
with no free object-language variables. Output order belongs to the query
specification. Command names, reporting options, and local context extensions
belong to the enclosing request rather than the formula grammar.

This separates a narrow query from a query facility that also supports temporary
definitions or options. Definitions can be context entries while the narrow
query keeps its output/formula structure. If a command later permits temporary
context additions, their scope must be restricted to that request and must not
leak into the following document context. No local-extension spelling is selected.

Additional formula constructs, declaration forms, and commands can consequently be
reviewed independently. This does not require every variant to permit every
formula in every declaration position: ground facts and restricted rule bodies
can retain their own formation requirements.

## Open syntax questions

- **Document visibility:** does each command see only preceding context entries,
  or declarations from the whole document? The interleaved workflow motivates
  sequential visibility, but forward references and grouping later recursive
  definitions still need a coherent rule. No new visibility rule is implemented.
- **Formula notation and scope:** choose connective/quantifier spellings,
  precedence, grouping, and shadowing rules. Decide whether implicitly conjunctive
  formula blocks are also admitted, and, if standalone `exists` statements are
  allowed in them, precisely where their bindings end. Output binders, quantified
  variables, and vocabulary declarations have separate scopes.
- **Query header details:** settle whether the tuple/formula separator is omitted
  or written explicitly, and specify empty and repeated output-variable handling.
  Braces are not necessary merely to identify the query command.
- **Embedding boundary:** decide the role of `dsl` as a Lean command or a value
  expression, how multiple command results are exposed, and whether/how named
  contexts are reused across documents. The reporting workflow motivates a command
  embedding but has not selected one.
- **Lineage compatibility:** check the declaration/formula/command boundaries
  against later rule, relational-modeling, ontology, and graph fragments. Check
  whether optional command-local context forms need distinct grouping.
- **Many-sortedness:** revisit the [suspended extension question](#sorts-and-typing-as-a-candidate-extension)
  before fixing notation that might need sort annotations. No typing decision is
  implied by the named-position syntax.

This review concerns grammar, grouping, binding, visibility, and modularity.
Algorithms and concrete query semantics are separate design concerns; differences
there do not by themselves require different query wrappers. The existing
[semantic contracts](#semantic-contracts) remain independently applicable to the
lineage. Review should assess the candidate on these stated grounds without
inferring an unstated user preference or treating a recommendation as a decision.

# Current state

`main` contains the pre-S1 library/executable scaffold, verification tooling, and
the knowledge bundle. Its current work is the surface-language and overview
review described above. No implementation phase is active, and no proposed
syntax migration has been applied.

A completed S1 reference implementation is preserved on local branch
`reference/s1-current-syntax` at commit
`1ea0211351586f6d669b35edf112607494945123`. It includes the finite-facts and
conjunctive-query source, proofs, checks, examples, README, and contemporaneous
knowledge. Its syntax is unchanged: a combined `db` block with named relation
positions and `query { select …; where … }` with `?`-prefixed variables. It does
not implement the candidate `dsl`, `#query`, independent quantified formula
grammar, or `#check` notation. Consult it with `git show
reference/s1-current-syntax:<path>` or a separate worktree; the reference is not
merged into `main`.

The [roadmap](./roadmap.md) records S1 as preserved reference work and leaves
later phases planned. The independent design review precedes any selection of
further implementation work.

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
