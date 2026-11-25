---
type: Language Design
title: "Logic DSL Surface Language Specification"
description: "Informally specifies the shared surface language, fragment-specific forms, and open grammar decisions across the lineage."
tags: ["surface-syntax", "language-lineage", "examples"]
timestamp: 2026-11-25T09:08:06Z
---

# Surface language specification

This informal specification defines how to write programs across the
[DSL lineage](./overview.md#language-lineage). It covers document structure,
declarations and binders, naming, logical notation, and requests. The
[side-by-side examples](#surface-examples) show how each fragment uses these
forms. Implementation rounds settle the remaining
[grammar and elaboration choices](#choices-for-implementation-rounds).

## Shared surface core

- Use a sequential `dsl { … }` document. The block grammar reads each item
  followed by a semicolon, including the final item. The item grammar describes
  the declaration, sentence, or request itself. Declarations and sentences
  extend the context for subsequent items.
- Write facts, rules, model constraints, and ontology axioms directly as
  sentences. Each fragment determines its admitted sentence forms.
- Use `def` to introduce vocabulary explicitly, including predicates, term
  symbols, ontology individuals, and graph-local blank nodes where applicable.
  A declaration can include a `:=` body whose category is determined by the
  fragment. Quoted literals are written directly where supported.
- Bind source variables in definition headers where they bind a body, or with
  `∃` and `∀` in formulas. Signature-only argument labels describe
  positions. Query results associate output labels with computed values or
  substitutions.
- Use `#`-prefixed requests to report results from the current context.
  Named requests obtain their output signature or predicate from the named
  declaration. Inline query binders are a possible shorthand for a
  request-local definition.
- Reuse notation and logical meaning where constructs align across families.
  Preserve familiar grammatical structure as a later variant adds expressions
  or declarations.
  Relation-valued expressions, ontology concepts, and graph patterns have
  the grammar and representation their own constructs require.

These are project design choices. The [textbook and language comparison](../references/query-notation.md)
establishes several legitimate teaching presentations, including calculus,
rules/tableaux, and Alloy's explicitly quantified constraint blocks. It supplies
no comparative learning-outcome evidence and does not make a particular custom
wrapper an industry standard.

## Identifier conventions

Use English names written with ASCII letters. Use underscores to separate words
in `snake_case` names.

| Role | Convention | Examples |
|---|---|---|
| Atomic names, graph property values, blank-node handles, and term constructors | `snake_case` | `alice`, `"works_at"`, `workplace`, `cons` |
| Bound variables and argument labels | `snake_case` | `person`, `source_node` |
| Predicates, views, concepts, roles, and types | `UpperCamelCase` | `Works`, `StaffInNewZealand`, `Organization` |

## Logical notation

Use Unicode in the maintained examples. Each admitted first-order connective
or quantifier also has an English spelling. Both forms use the same
precedence, binding scope, and semantic representation.

| Unicode | English |
|---|---|
| `∧` | `and` |
| `∨` | `or` |
| `¬` | `not` |
| `→` | `implies` |
| `∃` | `exists` |
| `∀` | `forall` |

Introduce each pair when its construct enters the lineage. F0 begins with
ground atoms. Q1 introduces conjunction and existential quantification, so
expanding `and` to `∧` is the first example of a DSL macro. Use the same
operand grammar for both spellings. [Lean macros](https://lean-lang.org/doc/reference/latest/Notations-and-Macros/Macros/)

## Shared document and sequential context

The `dsl { … }` document contains context-building declarations and `#`-prefixed
commands. Declarations extend the context for subsequent items. In F0/Q1, a
relation signature must precede each fact or command that uses it. Commands
report results using the context at their position and preserve that context for
subsequent items. This supports writing a query, adding facts, and asking again
in the same document. Requests include `#query` and `#check`. Processing can
carry the document context as data, with formula binders scoped inside the items
that introduce them.

In F0, declaring an existing relation name again gives a diagnostic. Each
name keeps the signature against which its ground atoms were checked.

The [F0/Q1 comparison](#f0-and-q1) interleaves declarations, facts, and queries
in a complete document.

The `#` prefix borrows Lean's interactive-command convention. The DSL defines
context preservation as part of its request contract. The embedding can report
source-associated results through Lean's message log.
[Lean interactive commands and reporting](../references/lean.md#interactive-commands-and-reporting)

A standalone read–eval–print loop (REPL) is a possible interface to the same item
grammar. Each submission can use the context left by previous successful items.
The document and interactive interfaces can share item processing and report
results through their respective host. The REPL is a design option for later work.

## Independent formulas and narrow query specifications

In a language with formulas, formula syntax has its own connectives, grouping,
and variable binders. The constructs that consume those formulas refer to that
language's formula grammar. Each family can share notation for the constructs it
has in common with other families. At the AST boundary, command wrappers and
query output specifications are distinct from the representation of the formulas
or expressions they consume.

The name-only form `#query Name;` looks up a relation or named result and
reports the assignments that satisfy it. For an F0 relation, the signature
labels name the output positions and each asserted tuple supplies their
values. For a formula query, the output names identify the free variables
whose bindings the author asks to see.
Q1 adds views such as
`def StaffInNewZealand(p) := ∃ o, Works(p, o) ∧ Located(o, "nz");`.
In a formula view, the `def` header binds the ordered output variables and
the formula's own quantifiers bind hidden variables. The example evaluates
the view using the facts visible at each request.

M1 uses `#query model for 3;` to request one model satisfying the declarations
and constraints in the current context. The `model` argument selects model
finding, and `for` introduces the finite search scope. M1's design specifies
what the numeric bound measures.

An inline form such as `#query (p) formula;` could elaborate to a request-local
definition and a name-only request. The inline header would supply the
definition's output variables in the same order. The temporary name and
definition would be scoped to the request, preserving the surrounding context.

Additional formula constructs, declaration forms, and commands can consequently be
reviewed independently. This does not require every variant to permit every
formula in every declaration position: ground facts and restricted rule bodies
can retain their own formation requirements.

## Query answer notation

An assignment-valued `#query` displays a bracketed collection of answers.
Each answer is a brace-delimited mapping. Write each binding as
`name: value`, separating bindings and answers with commas. Use the output
names from the declaration, in header order, and write values in the target
language's surface notation. In F0 this gives identifier keys and quoted
string constants with the same escaping as in a fact.

For example, given `def Works(person, org);` and two employment facts,
`#query Works;` can report the following assignments.

```text
[{person: "alice", org: "lab"}, {person: "ben", org: "clinic"}]
```

Each mapping has distinct keys. F0 requires distinct position labels within
each declaration and reports a repeated label at its second occurrence. A formula query reports only its output bindings. For the view above, Alice's answer is `{p: "alice"}`. The existential
witness for `o` stays local to the formula.

An empty result is `[]`. One solution with no output bindings is `[{}]`.
The collection preserves the fragment's answer multiplicities. F0 displays
distinct assignments in lexicographic order of their value tuples for
reproducibility. A bag-valued graph query displays repeated solutions as
repeated mappings. The model-finding form `#query model for …` returns a
model and has its own result contract.

## Closed-sentence checks

`#check sentence;` asks whether a closed sentence holds under the
reasoning contract of the current context. F0 can check a ground atom and Q1
can evaluate a closed conjunctive formula over the currently asserted facts. D1/D2
can check admitted sentences against their selected rule interpretation. A P1
check would search for a proof of a closed goal and report a resource limit
as an inconclusive result. R1's relation-valued expressions serve as inputs
to the constraints introduced by M1.

M1 could use `#check sentence for 3;` to search for a counterexample within the
stated scope. O1/O2 would check whether an inclusion or individual assertion
holds in every model of the current ontology. G2 would check entailment under
its graph semantics. A failed claim is a reported result, distinct from a
diagnostic about the form or names of the sentence.

## Choices for implementation rounds

- **Definition completion:** decide whether a later item can complete a
  signature-only `def` with a body. If supported, specify signature compatibility
  and the context available before and after completion.
- **Formula grouping and scope:** specify precedence, grouping, and shadowing.
  Decide whether to admit implicitly conjunctive formula blocks. Output binders,
  quantified variables, and vocabulary declarations have separate scopes.
- **Query definitions and scope:** specify how formula views handle empty and
  repeated output positions and what an M1 scope bounds. If an inline query
  shorthand is added, choose its spelling and request-local scope.
- **Closed-sentence checks:** choose the admitted sentences and reported
  outcomes in each fragment offering `#check`.
- **Sort declarations and annotations:** for Q1S, specify how sorts are declared,
  how constants acquire sorts, and whether binders need annotations.
- **Horn vocabulary:** specify how P1 distinguishes declared predicate
  symbols from declared term constructors.
- **Graph syntax and semantics:** specify the scope of blank-node declarations,
  how G2 assigns schema meanings to property values, and the domain of V1
  validation. The [Q2 example](#q2) binds graph-pattern
  variables in a `def` header and uses projection notation for bag-valued
  answers. The [V1 example](#v1) uses `#validate Name;`
  to report assignments that make a named predicate false on the supplied graph.
- **Embedding boundary:** decide the role of `dsl` as a Lean command or a value
  expression, how multiple command results are exposed, and whether/how named
  contexts are reused across documents. The reporting workflow motivates a command
  embedding but has not selected one.
- **Definition groups:** choose their scopes if a later increment needs
  mutually visible definitions or a command-local context.

# Surface examples

These are design sketches for the [language lineage](./overview.md#language-lineage).
The first table shows a complete document. Later tables show selected items and
assume supporting vocabulary, data, or prefixes where needed. The DSL column
follows the [identifier conventions](#identifier-conventions) and uses
[Unicode logical notation](#logical-notation). The right column gives the
corresponding fragment of a real language.

## F0 and Q1

Declare and populate two relations and define a view of people working at a
New Zealand organization. Query the same view twice. The second query evaluates
it with Bob's new fact in scope. `DISTINCT` gives the SQL view set-valued
answers. [PostgreSQL views](https://www.postgresql.org/docs/18/sql-createview.html)

| Logic DSL | SQL |
|---|---|
| `dsl {` | |
| `def Works(person, org);` | `CREATE TABLE Works (person text, org text);` |
| `def Located(org, country);` | `CREATE TABLE Located (org text, country text);` |
| `Works("alice", "lab");` | `INSERT INTO Works VALUES ('alice', 'lab');` |
| `Located("lab", "nz");` | `INSERT INTO Located VALUES ('lab', 'nz');` |
| `def StaffInNewZealand(p) := ∃ o,` | `CREATE VIEW NZStaff AS SELECT DISTINCT w.person` |
| `Works(p, o) ∧ Located(o, "nz");` | `FROM Works w JOIN Located l ON w.org = l.org` |
| | `WHERE l.country = 'nz';` |
| `#query StaffInNewZealand;` | `SELECT person FROM NZStaff;` |
| `#check ∃ p, Works(p, "lab");` | `SELECT EXISTS (SELECT 1 FROM Works WHERE org = 'lab');` |
| `Works("bob", "lab");` | `INSERT INTO Works VALUES ('bob', 'lab');` |
| `#query StaffInNewZealand;` | `SELECT person FROM NZStaff;` |
| `}` | |

## Q1S

With the sorts declared, the signatures can spell out which values occupy each
position. The Q1 view above can use the same body and output header. The
annotation syntax is schematic. With these signatures, `Works(x, o) ∧ Located(o, x)`
would require `x` to have both `Person` and `Country` sorts. [Soufflé types](https://souffle-lang.github.io/types)

| Logic DSL | Soufflé |
|---|---|
| `def Works(person: Person, org: Organization);` | `.decl Works(person:Person, org:Organization)` |
| `def Located(org: Organization, country: Country);` | `.decl Located(org:Organization, country:Country)` |

## D1 and D2

Declare signatures with `def` and write each rule as a sentence. The first two
rules express reachability in D1. The last rule adds a stratified absence test
in D2. The request asks for all columns of `Allowed` in signature order.
[Soufflé rules](https://souffle-lang.github.io/rules) · [Soufflé output directives](https://souffle-lang.github.io/directives#output-directive)

| Logic DSL | Soufflé |
|---|---|
| `def Edge(src, dst);` | `.decl Edge(src:symbol, dst:symbol)` |
| `def Reach(src, dst);` | `.decl Reach(src:symbol, dst:symbol)` |
| `∀ x y, Edge(x, y) → Reach(x, y);` | `Reach(x, y) :- Edge(x, y).` |
| `∀ x y z,` | |
| `Edge(x, y) ∧ Reach(y, z) → Reach(x, z);` | `Reach(x, z) :- Edge(x, y), Reach(y, z).` |
| `def Blocked(node);` | `.decl Blocked(node:symbol)` |
| `def Allowed(src, dst);` | `.decl Allowed(src:symbol, dst:symbol)` |
| `∀ x z,` | |
| `Reach(x, z) ∧ ¬Blocked(z) → Allowed(x, z);` | `Allowed(x, z) :- Reach(x, z), !Blocked(z).` |
| `#query Allowed;` | `.output Allowed` |

## P1

The query asks for substitutions found by searching the unary goal `Listed`.
Its clause calls `Member` with a particular list, so the requested answer
has one slot. The sketch uses `def` for `Member` and the term constructors
`cons` and `nil`. P1 design will specify how the elaborated vocabulary
distinguishes these roles. [Prolog structured terms](https://book.simply-logical.space/src/text/1_part_i/1.3.html)

| Logic DSL | Prolog |
|---|---|
| `def Member(element, list);` | |
| `def cons(head, tail);` | |
| `def nil();` | |
| `∀ x t, Member(x, cons(x, t));` | `member_of(X, [X\|_]).` |
| `∀ x y t,` | |
| `Member(x, t) → Member(x, cons(y, t));` | `member_of(X, [_\|T]) :- member_of(X, T).` |
| `def Listed(element);` | |
| `∀ x, Member(x, cons("alice", cons("bob", nil()))) → Listed(x);` | `listed(X) :- member_of(X, [alice, bob]).` |
| `#query Listed;` | `?- listed(X).` |

## R1 and M1

R1 definitions have relation-valued bodies. Here `Works` relates people to
organizations and `Located` relates organizations to countries. M1 adds a
constraint over the relations and uses `#query model` to request one satisfying
model within a finite scope. M1's design determines what the bound measures.
[Alloy commands and scopes](https://alloytools.org/spec.html#command-section)

| Logic DSL | Alloy |
|---|---|
| `def Employed(person) := π(person) Works;` | `fun employed : set Person { works.Organization }` |
| `def InCountry(person, country) := Works · Located;` | `fun inCountry : Person -> Country { works.located }` |
| `∀ p, Person(p) → p ∈ Employed;` | `fact { Person in employed }` |
| `#query model for 3;` | `run {} for 3` |

## O1 and O2

O1 uses the same `def` declaration shape for concept and role names.
The body of the unary definition is a concept expression with an implicit
subject. O2 declares the individual name `alice`, adds an assertion about
her, and asks for a consequence. The ontology's interpretation determines
the name's denotation. [OWL Manchester syntax](https://www.w3.org/TR/owl2-manchester-syntax/)

| Logic DSL | OWL Manchester syntax and reasoner |
|---|---|
| `def Organization(org);` | `Class: Organization` |
| `def Works(person, org);` | `ObjectProperty: works` |
| `def Employed(person) := ∃ Works.Organization;` | `Class: Employed EquivalentTo: works some Organization` |
| `def Person(person);` | `Class: Person` |
| `Person ⊑ Employed;` | `SubClassOf: Employed` |
| `#check Person ⊑ ∃ Works.⊤;` | Ask whether `Person` is a subclass of `works some owl:Thing`. |
| `def alice;` | `Individual: alice` |
| `Person(alice);` | `Types: Person` |
| `#check Employed(alice);` | Ask whether `alice` is an instance of `Employed`. |

## G1 and G2

G1 uses a declared ternary relation. `OrgGraph` is the name chosen
in this document. Named graph terms use quoted strings. In G1, a bare-name
declaration such as `def workplace;` introduces a graph-local blank node with a
fresh identity. Predicate signatures have argument parentheses. Each later
occurrence of `workplace` refers to that node, and each triple enters the context
at its own position. Turtle expresses the sharing by repeating `_:workplace`. G2 uses
the `"sub_class_of"` and `"is_instance_of"` property values in its selected schema
inference. Distinct source IRIs can map to distinct quoted names in this
comparison. Turtle's IRI, prefix, and base syntax stays on the source-language
side.
[Turtle](https://www.w3.org/TR/turtle/) · [RDF blank nodes](https://www.w3.org/TR/rdf11-mt/#blank-nodes) · [SPARQL RDFS entailment](https://www.w3.org/TR/sparql11-entailment/#RDFSEntRegime)

| Logic DSL | Turtle and SPARQL |
|---|---|
| `def OrgGraph(subject, property, object);` | |
| `OrgGraph("lab_class", "sub_class_of", "organization_class");` | `ex:Lab rdfs:subClassOf ex:Organization .` |
| `OrgGraph("lab", "is_instance_of", "lab_class");` | `ex:lab a ex:Lab .` |
| `def workplace;` | |
| `OrgGraph("alice", "works_at", workplace);` | `ex:alice ex:worksAt _:workplace .` |
| `OrgGraph(workplace, "is_instance_of", "lab_class");` | `_:workplace a ex:Lab .` |
| `#check OrgGraph("lab", "is_instance_of", "organization_class");` | `ASK { ex:lab a ex:Organization }` under RDFS entailment |

## Q2

The `StaffMatches` header binds both variables in the graph pattern. A second
definition projects onto `p` using the projection notation from R1. Q2 keeps
one output row per match, so two qualifying organizations for Alice yield two
rows. [SPARQL projection and duplicates](https://www.w3.org/TR/sparql11-query/#modProjection)

| Logic DSL | SPARQL |
|---|---|
| `def StaffMatches(p, o) :=` | `SELECT ?p WHERE {` |
| `OrgGraph(p, "works_at", o) ∧` | `?p ex:worksAt ?o .` |
| `OrgGraph(o, "located_in", "nz");` | `?o ex:locatedIn ex:nz .` |
| | `}` |
| `def StaffInNewZealand(p) := π(p) StaffMatches;` | |
| `#query StaffInNewZealand;` | |

## V1

`EmployerPresent` is a unary predicate over graph nodes. Its body uses
ordinary logical implication. It is false exactly when `p` is a person
with no recorded employer. `#validate` reports the assignments that make
the named predicate false. The comparison assumes the same people are
identified in both graphs.
[SHACL class targets](https://www.w3.org/TR/shacl/#targetClass) · [SHACL minimum count](https://www.w3.org/TR/shacl/#MinCountConstraintComponent)

| Logic DSL | SHACL in Turtle |
|---|---|
| `def EmployerPresent(p) :=` | `ex:EmployerPresent a sh:NodeShape ;` |
| `OrgGraph(p, "is_instance_of", "person_class") →` | `sh:targetClass ex:Person ;` |
| `(∃ o, OrgGraph(p, "works_at", o));` | `sh:property [ sh:path ex:worksAt ; sh:minCount 1 ] .` |
| `#validate EmployerPresent;` | Validate the data graph against this shape. |
