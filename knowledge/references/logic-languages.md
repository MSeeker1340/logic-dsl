---
type: Research Reference
title: "Logic-Based Modeling Language Sources"
description: "Assesses primary sources for the selected language fragments and the semantic boundaries between lineage branches."
tags: ["logic-programming", "relational-modeling", "description-logics", "rdf", "primary-sources"]
timestamp: 2026-12-09T02:00:00Z
---

# Role of these sources

The [lineage](../project/overview.md#language-lineage) is a project design, not a
lineage claimed by these authors. The sources below establish the relevant
constructs and semantic distinctions. Review was at planning depth: selected
manual sections and examples, not implementation conformance, verified algorithms,
or a complete literature survey. Detailed language contracts and proof goals are selected during the
[active phase](../project/roadmap.md#working-within-a-phase).

# Terminology

Use **logic-based modeling languages** as the project's descriptive umbrella for
its programming, query, specification, and ontology branches. Daniel Jackson's
[Alloy presentation](https://people.csail.mit.edu/dnj/talks/microsoft05/microsoft05.pdf)
uses this wording for Alloy. Its use for our whole lineage is a project choice,
not a claim of a universally standardized language classification.

**Knowledge representation and reasoning (KRR)** is a nearby established research
field: the [KR conference topics](https://kr.org/KR2026/call_main_track.html)
include description logics, logic programming, ontologies, constraints, and graph
reasoning. Use it for literature discovery. **Logic programming** names a branch
of the lineage rather than the whole; the
[OWL primer](https://www.w3.org/TR/owl-primer/) describes OWL as a knowledge
representation language and explicitly distinguishes it from programming.

Keep the modeling use of *model* distinct from its model-theoretic use. The
[Alloy introduction](https://alloytools.org/about) calls a collection of constraints
a model and describes the structures it admits; the
[OWL model definition](https://www.w3.org/TR/owl2-direct-semantics/#Models)
uses model for a suitable interpretation of an ontology. In semantic exposition,
call the document a specification or knowledge base and its satisfying structures
models, with any language-specific refinements stated explicitly.

# Queries, rules, and search

The [query-notation comparison](./query-notation.md) records the textbook and
implemented-language evidence behind the shared surface design.
Calculus, rule/tableau presentations, and Alloy's quantified constraint blocks
provide different precedents; none establishes comparative learning outcomes for
the project's proposed notation. The exact design status belongs in the
[surface-language specification](../project/surface-language-specification.md#surface-language-specification).

- The [Soufflé tutorial](https://souffle-lang.github.io/tutorial), introduction and
  transitive-closure example, motivates function-free finite-domain Datalog and
  recursive reachability. Its discussion of arithmetic extensions explains why
  unrestricted arithmetic is outside D1's finite-closure contract. Soufflé as a
  whole is more expressive than our selected fragment.
- The [Soufflé language documentation](https://souffle-lang.org/datalog-language),
  clauses and negation, specifies stratified negation by excluding dependency
  cycles through negation. D2 also states its own variable-safety rules explicitly.
- Peter Flach's [Simply Logical, §2.3](https://book.simply-logical.space/src/text/1_part_i/2.3.html)
  develops first-order terms, substitutions, and unification.
  [§3.1](https://book.simply-logical.space/src/text/1_part_i/3.1.html) explains
  SLD-resolution, selection, and the difference between an SLD tree and Prolog's
  traversal. These support P1's separation of clause meaning, unification, and
  search behavior. P1 deliberately uses finite terms with occurs-check.

F0/Q1 use a small relational vocabulary and conjunctive-query fragment selected
for this project. R1's exact schema discipline and Q1-to-R1 translation require
explicit definitions; syntax similarity alone is no translation evidence.

# Sorts and static typing

- [SMT-LIB 2.7 reference](https://smt-lib.org/papers/smt-lib-reference-v2.7-r2026-09-09.pdf),
  chapter 5, distinguishes signatures, well-sorted terms, and structures. It is
  a reference for separating argument-sort requirements from semantic domains,
  not a selected syntax or a dependency.
- [Soufflé types](https://souffle-lang.github.io/types) and
  [relation declarations](https://souffle-lang.github.io/relations) illustrate
  named, typed relation attributes and restrictions on variables used across
  differently typed positions.
- [Alloy types and overloading](https://alloytools.org/spec.html) provides another
  discipline involving arity, signatures, and relational types. It should not be
  identified with a simple collection of disjoint sort domains.

These sources inform the sort discipline for
[Q1S](../project/overview.md#many-sorted-facts-and-queries). Soufflé's attribute
checks and Alloy's disjoint-join diagnostics illustrate how a static check can
identify an incompatible join before evaluation. Q1S uses conjunctive queries
to study that distinction.

# Finite relational models

The [Alloy language specification](https://alloytools.org/spec.html), sections on
relational expressions, formulas, commands, and scope, supplies the comparison for
R1/M1: relations compose, quantifiers constrain structures, transitive closure is
an operator, and analysis searches within stated bounds. M1 selects a static
fragment, omitting temporal operators and integer bitwidth behavior. Bounded
absence of a counterexample does not prove unbounded validity.

# Ontologies

The [OWL 2 Direct Semantics](https://www.w3.org/TR/owl2-direct-semantics/), §2.2–2.3,
provides interpretation tables for Boolean class expressions, role restrictions,
class axioms, and individual assertions. O1/O2 select the ALC constructors and
ABox assertions from this style of semantics. The specification is broader than
ALC and is not itself a tutorial on ALC reasoning algorithms.

The [OWL 2 primer](https://www.w3.org/TR/owl-primer/), §5.2, explains property restrictions and open-world
reasoning; §4.7 explains the absence of a unique-name assumption. These distinctions
motivate the unnamed-parent and shared-denotation examples. O1/O2 define
model-theoretic entailment and verify worked examples in Lean. For general
ALC inclusions, [Baader’s lecture notes on type elimination](https://lat.inf.tu-dresden.de/teaching/ws2017-2018/DL/dl4ho.pdf#page=23)
explain how to discard types that lack required successors. O2 adds
assignments of surviving types to named individuals for its assertion
checks. [S7 implementation record](../project/s7-progress.md#entailment-checks)

# Graph representation, inference, querying, and validation

The graph DSL examples use quoted strings as symbolic names. Map source IRIs
to distinct quoted names in each comparison, preserving repeated uses of the
same name. The source syntax supplies its own namespace and IRI handling.
The project scope is recorded in the
[graph semantic contract](../project/overview.md#semantic-contracts).

- [RDF 1.1 Concepts](https://www.w3.org/TR/rdf11-concepts/), §3, defines graph terms
  and triple positions. [RDF 1.1 Semantics](https://www.w3.org/TR/rdf11-mt/), §5,
  supplies existential blank-node interpretation and simple entailment; §9 and
  appendix A supply RDFS conditions and inference patterns. G1/G2 select explicit
  subsets; a few materialization rules do not establish full RDF/RDFS conformance.
- [SPARQL 1.1 Query](https://www.w3.org/TR/sparql11-query/), §5.1, §15.2–15.3, and
  §18.3–18.5, defines basic graph patterns, projection, duplicate handling, solution
  mappings, and query algebra. Q2 uses BGPs and SELECT over a single supplied
  graph. Query blank-node labels and the richer operators are deferred; bags are
  retained even in the initial subset.
- [SHACL](https://www.w3.org/TR/shacl/), §2–3 and §4.1–4.2, specifies shapes,
  targets, reports, class constraints, and cardinality constraints. V1 selects
  nonrecursive, single-property examples and states its inference policy. This is
  graph validation, a different service from O2's model-theoretic entailment.

# Optional branch entry points

- The [SWI-Prolog CLP(FD) manual](https://www.swi-prolog.org/man/clpfd.html),
  introduction, domains, and labeling, motivates constraint stores, propagation,
  and explicit enumeration for a possible CLP extension.
- The [Potassco guide](https://potassco.org/guide/) is the primary entry point for
  a possible ASP extension. A detailed semantics assessment belongs to its phase planning;
  the guide's contents were surveyed, not treated as a completed ASP design.
- [OWL 2 Profiles](https://www.w3.org/TR/owl2-profiles/), §2–4, distinguishes EL,
  QL, and RL, motivating comparisons around existential descriptions, rewriting,
  and rule reasoning. An OWL-profile comparison should select a precise fragment. These profiles are
  not successive extensions of ALC or one another.
- OWL Direct Semantics supplies the constructor meanings for richer description logics; SPARQL's
  graph-pattern and algebra sections supply possible graph-query extensions. Neither
  source justifies combining all features without further analysis.

These are reference choices. No source is adopted as a Lean library or external
solver dependency. Host-specific implementation references remain in the
[Lean catalog](./lean.md); [PLAI](./plai-reading-guide.md) provides supplementary
language-design background.
