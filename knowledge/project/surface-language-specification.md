---
type: Language Design
title: "Logic DSL Surface Language Specification"
description: "Specifies conventions shared across the language family and illustrates them with examples from individual fragments."
tags: ["surface-syntax", "language-lineage", "examples"]
timestamp: 2026-12-09T02:00:00Z
---

# Surface language specification

This specification records the conventions shared across the
[DSL lineage](./overview.md#language-lineage). It covers document structure,
declarations and binders, naming, logical notation, and requests. The
[side-by-side examples](#surface-examples) show how individual fragments use
these conventions. Each fragment's chapter owns its detailed language contract.

## Shared surface core

- Use a sequential `dsl { … }` document. The block grammar reads each item
  followed by a semicolon, including the final item. The item grammar describes
  the declaration, sentence, or request itself. Declarations and sentences
  extend the context for subsequent items.
- Resolve names and interpret requests using the DSL document's own
  vocabulary and semantics. Lean provides the parser and host for the
  implementation.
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
| Predicates, concepts, roles, and types | `UpperCamelCase` | `Works`, `StaffInNewZealand`, `Organization` |

## Logical notation

Use the standard logical symbols for connectives and quantifiers. Q1
uses `∧` for conjunction and `∃` for existential binding. Where later
languages admit disjunction, negation, implication, or universal
binding, use `∨`, `¬`, `→`, and `∀`, respectively.

## Shared document and sequential context

The `dsl { … }` document contains context-building declarations and `#`-prefixed
commands. Declarations extend the context for subsequent items. In documents
of relational facts and conjunctive queries, a relation signature must precede
its use in an assertion or request. Requests report results using the context
at their position and preserve it for subsequent items. Formula binders are
scoped within the items that introduce them.
[Facts and conjunctive queries example](#facts-and-conjunctive-queries)

Within a fact document, each relation name has a single declaration.
Each such document begins with an empty vocabulary and fact set.

## Independent formulas and narrow query specifications

In a language with formulas, formula syntax has its own connectives, grouping,
and variable binders. The constructs that consume those formulas refer to that
language's formula grammar. Each family can share notation for the constructs it
has in common with other families.

The name-only form `#query Name;` looks up a relation or named result and
reports the assignments that satisfy it. For a declared relation, the signature
labels name the output positions and each asserted tuple supplies their
values. For a formula query, the output names identify the parameters whose
values appear in each satisfying tuple.
Q1 adds relation definitions such as
`def StaffInNewZealand(p) := ∃ o, Works(p, o) ∧ Located(o, "nz");`.
The signature binds the ordered output variables, and the formula's own
quantifiers bind local variables. The definition's body is evaluated using
the facts visible at each request.

M1 uses `#query model for 3;` to request one model satisfying the declarations
and constraints in the current context. The `model` argument selects model
finding, and `for` bounds the total number of atoms in one shared domain.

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
language's surface notation.

For example, given `def Works(person, org);` and two employment facts,
`#query Works;` can report the following assignments.

```text
[{person: "alice", org: "lab"}, {person: "ben", org: "clinic"}]
```

Each mapping has distinct keys. Relation signatures require distinct position
labels within each declaration. A formula query reports only the bindings named
in its output header. For the defined relation above, Alice's answer is `{p: "alice"}`.
The existential witness for `o` stays local to the formula.

An empty result is `[]`. One solution with no output bindings is `[{}]`.
The collection preserves the fragment's answer multiplicities. Queries over
recorded facts display distinct assignments in lexicographic order of their
value tuples. A bag-valued graph query displays repeated solutions as
repeated mappings. The model-finding form `#query model for …` returns a
model and has its own result contract.

## Closed-sentence checks

`#check sentence;` asks whether a closed sentence holds under the
reasoning contract of the current context. A ground atom holds when its
tuple is among the available facts. A closed conjunctive formula is
evaluated over the visible facts. D1/D2 accept any closed Q1 formula and
evaluate it against the rule closure available at that document position. A P1
check would search for a proof of a closed goal and report a resource limit
as an inconclusive result. R1's relation-valued expressions serve as inputs
to the constraints introduced by M1.

M1 could use `#check sentence for 3;` to search for a counterexample within the
stated scope. O1/O2 decide whether a sentence follows from the current
ontology. G2 checks whether a triple, class membership, or schema statement belongs to
the closure of the current ontology under its selected rules. A failed claim is a reported result,
distinct from a diagnostic about the form or names of the sentence.

## Open language choices

These choices concern future increments. Q1 requires a fresh name for each
declaration or definition, writes conjunction explicitly, and queries a
relation by name within its document. [Completed Q1 contract](./s2-progress.md#query-contract)

- **Definition completion:** decide whether a later item can complete a
  signature-only `def` with a body. If supported, specify signature compatibility
  and the context available before and after completion.
- **Formula blocks.** Decide whether to admit implicitly conjunctive blocks
  as a shared form.
- **Inline requests.** If an inline query shorthand is adopted, choose its
  spelling and request-local scope.
- **Document contexts:** decide whether later fragments can name and reuse
  contexts across documents.
- **Definition groups:** choose their scopes if a later increment needs
  mutually visible definitions or a command-local context.

# Surface examples

The first table shows a complete document in the implemented Q1 language.
Later tables sketch fragments in the [language lineage](./overview.md#language-lineage) and
assume supporting vocabulary, data, or prefixes where needed. The DSL column
follows the [identifier conventions](#identifier-conventions) and uses
[Unicode logical notation](#logical-notation). The right column gives the
corresponding fragment of a real language.

## Facts and conjunctive queries

Declare and populate two relations and define the relation of people working at a
New Zealand organization. Query the defined relation twice. The second query
evaluates it with Bob's new fact in scope. `DISTINCT` gives the SQL view set-valued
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
position. The Q1 definition above can use the same body and output header. The
annotation syntax is schematic. With these signatures, `Works(x, o) ∧ Located(o, x)`
would require `x` to have both `Person` and `Country` sorts. [Soufflé types](https://souffle-lang.github.io/types)

Sorted object names are declared with `def` and then used as identifiers in
facts and formulas, for example `def alice : Person;` and `Works(alice, lab);`.
Formula variables are also identifiers; in a definition body or binder scope,
the variable takes precedence over a constant with the same spelling.

| Logic DSL | Soufflé |
|---|---|
| `def Works(person: Person, org: Organization);` | `.decl Works(person:Person, org:Organization)` |
| `def Located(org: Organization, country: Country);` | `.decl Located(org:Organization, country:Country)` |

## D1 and D2

Declare signatures with `def` and write each rule as a sentence. The Q1
formula-definition action, `def Name(outputs) := q1Formula;`, is also available
in D1 and D2; its named query evaluates the formula against the current rule
closure. The independent `#check q1Formula;` action tests a closed formula
against that same closure. The first two rules express reachability in D1. The
last rule adds a stratified absence test in D2. The request asks for all
columns of `Allowed` in signature order.
Q1's `q1Atom` notation is reused for rule atoms. A D1 body is a nonempty flat
sequence of positive atoms joined by `∧`; D2 also permits negated atoms in
that sequence. Rule bodies are premise lists rather than nested Q1 formulas:
they do not admit existential binders or grouping parentheses. Parentheses
still delimit each atom's argument list. Variables in an explicit `∀` prefix
range over the finite set of names in the facts and visible rules. They need
not occur in positive premises: remaining assignments are enumerated before
the head is derived or a negated premise is checked.
Q1 formula checks and formula-defined query relations are document actions
separate from this flat rule grammar.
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
has one slot. P1 makes declaration roles explicit with a type annotation:
`: Predicate` declares a predicate and `: Constructor` declares a term
constructor. Predicate declarations supply argument labels for query answers;
constructor declarations supply arity. Constructor applications are terms,
while predicates form atoms. The identifier naming conventions remain
conventions and do not determine a declaration's role.
[Implementation record](./s5-progress.md)
· [Prolog structured terms](https://book.simply-logical.space/src/text/1_part_i/1.3.html)

| Logic DSL | Prolog |
|---|---|
| `def Member(element, list) : Predicate;` | |
| `def cons(head, tail) : Constructor;` | |
| `def nil() : Constructor;` | |
| `∀ x t, Member(x, cons(x, t));` | `member_of(X, [X\|_]).` |
| `∀ x y t,` | |
| `Member(x, t) → Member(x, cons(y, t));` | `member_of(X, [_\|T]) :- member_of(X, T).` |
| `def Listed(element) : Predicate;` | |
| `∀ x, Member(x, cons("alice", cons("bob", nil()))) → Listed(x);` | `listed(X) :- member_of(X, [alice, bob]).` |
| `#query Listed;` | `?- listed(X).` |

Clause variables are local to one clause. Every variable used in a clause must
be listed in its `∀` prefix; a prefix variable may be unused, since quantifying
a variable absent from the clause is vacuous.

P1 searches clauses in source order and expands the leftmost goal, exploring
branches depth first. Each successful branch yields an answer, so distinct
proofs may repeat an assignment. The search result records the clauses used in
each proof internally; the current `#query` display prints answer mappings
without those paths. `#query Name for n;` limits visited search states;
answers found before the bound remain valid, and the result says when further
search remains. See the [S5 record](./s5-progress.md) for the exact result
contract and outputs.

## R1 and M1

R1 embeds classical relational algebra over finite sets of tuples. A
definition can rename tuple positions in its header. The classical
operations are selection `σ(…)`, projection `π(…)`, Cartesian product
`×`, union `∪`, and difference `∖`. Selection compares two labeled
positions or compares a position with a quoted literal. For example,
`σ(org = "lab") Works` keeps the employment tuples for the lab.

Here `Works` relates people to organizations and `Located` relates
organizations to countries. Product, selection on the matching
organization values, and projection onto person and country compute
`InCountry`. Positional composition `Works · Located` expresses that
sequence directly. R1 then extends the classical algebra with positive
transitive closure `Edge⁺`.

M1 adds closed constraint sentences and uses `#query model for 3;` to
search nonempty domains of at most three atoms. Distinct quoted names in
the visible definitions and constraints count toward the scope. The search
chooses tuples for signature-only relations and evaluates definitions in
each candidate model.
[S6 contract and worked models](./s6-progress.md)
· [Alloy commands and scopes](https://alloytools.org/spec.html#command-section)

| Logic DSL | Alloy |
|---|---|
| `def Employed(person) := π(person) Works;` | `fun employed : set Person { works.Organization }` |
| `def InCountry(person, country) := Works · Located;` | `fun inCountry : Person -> Country { works.located }` |
| `∀ p, Person(p) → p ∈ Employed;` | `fact { Person in employed }` |
| `#query model for 3;` | `run {} for 3` |

## O1 and O2

In `dsl o1 { … }`, a `def` signature with one label introduces a
concept and a signature with two labels introduces a role. A unary
definition gives a name to a concept expression with an implicit subject.
Its body can refer to preceding declarations. Concepts admit `⊤`, `⊥`,
`¬`, `∧`, `∨`, and the role restrictions `∃ Role.Concept` and
`∀ Role.Concept`. Negation and restrictions bind tighter than conjunction
and disjunction. Conjunction binds tighter than disjunction, and both
associate to the right. Parentheses delimit a compound filler.

In `dsl o2 { … }`, a declaration such as `def alice;` introduces an
individual name. `Person(alice);` asserts concept membership and
`Works(alice, lab);` asserts a role edge between two named individuals.
A compound concept can also be asserted, as in `(∃ Works.⊤)(alice);`.
An interpretation assigns each name a denotation. Two names may denote the
same element, and a domain may include elements with no declared name.

`#check sentence;` uses the ontology preceding the request. The checker
reports `Entailed.` if the sentence holds in every model and
`Not entailed.` if a model falsifies it. Both fragments decide the result
from the ontology sentences and the claim.
[S7 implementation record](./s7-progress.md) · [OWL Manchester syntax](https://www.w3.org/TR/owl2-manchester-syntax/)

| Logic DSL | OWL Manchester syntax and reasoner |
|---|---|
| `def Organization(org);` | `Class: Organization` |
| `def Works(person, org);` | `ObjectProperty: works` |
| `def Employed(person) := ∃ Works.Organization;` | `Class: Employed EquivalentTo: works some Organization` |
| `def LabStaff(person);` | `Class: LabStaff` |
| `LabStaff ⊑ Employed;` | `SubClassOf: Employed` |
| `#check LabStaff ⊑ ∃ Works.⊤;` | Ask whether `LabStaff` is a subclass of `works some owl:Thing`. |
| `def alice;` | `Individual: alice` |
| `LabStaff(alice);` | `Types: LabStaff` |
| `#check Employed(alice);` | Ask whether `alice` is an instance of `Employed`. |

## G1 and G2

Use `dsl g1 { … }` and `dsl g2 { … }` for graph documents. A document
that uses ordinary triples declares one ternary relation with distinct
position labels. `OrgGraph` is the
name chosen here. Quoted strings name graph terms and properties. In G1, a
declaration such as `def workplace;` introduces a blank node whose identity
is local to the document. Later occurrences of the bare handle refer to that
same node in subject and object positions. Each triple is added at its own
position, and repeating it has the same effect as adding it once. G1 checks
membership in the current graph. Turtle expresses the sharing by repeating
`_:workplace`.

G2 adds dedicated statement forms. Quoted property names in ordinary triples
always name edges, even when their spelling resembles a schema form.

| G2 form | Meaning |
|---|---|
| `subclass(narrower, broader)` | Compose class inclusions and pass an instance to its superclasses. |
| `subproperty(narrower, broader)` | Compose property inclusions and copy edges to their superproperties. |
| `domain(property, class)` | Classify the subject of an edge with the specified property. |
| `range(property, class)` | Classify the object of an edge with the specified property. |
| `instance_of(node, class)` | Assert membership of a node in a class. |

Property arguments are quoted names. In node and class positions a quoted
name or a declared blank handle is allowed. G2 checks ordinary triples and
any of the five forms against the closure of the assertions visible at the
request. Reflexive inclusions can arise through cycles. Turtle supplies its
own IRI, prefix, and base syntax.
[Turtle](https://www.w3.org/TR/turtle/) · [RDF blank nodes](https://www.w3.org/TR/rdf11-mt/#blank-nodes) · [SPARQL RDFS entailment](https://www.w3.org/TR/sparql11-entailment/#RDFSEntRegime)

| Logic DSL | Turtle and SPARQL |
|---|---|
| `def OrgGraph(subject, property, object);` | |
| `subclass("lab_class", "organization_class");` | `ex:Lab rdfs:subClassOf ex:Organization .` |
| `instance_of("lab", "lab_class");` | `ex:lab a ex:Lab .` |
| `def workplace;` | |
| `OrgGraph("alice", "works_at", workplace);` | `ex:alice ex:worksAt _:workplace .` |
| `instance_of(workplace, "lab_class");` | `_:workplace a ex:Lab .` |
| `#check instance_of("lab", "organization_class");` | `ASK { ex:lab a ex:Organization }` under RDFS entailment |

## Q2

Use `dsl q2 { … }` for graph queries. The `StaffMatches` header binds both
variables of the graph pattern. Every header variable must occur in the
pattern, and every bare term in the pattern must be a header variable.
Variables can occur in all three triple positions and repeated occurrences
must agree. A second definition projects onto `p` using the projection
notation from R1. The projection list agrees with the new header in order
and selects columns of an earlier definition. Q2 keeps one output row per
match, so two qualifying organizations for Alice yield two rows. A matched
blank node is displayed with its local handle, such as `_:workplace`. The
document queries its recorded graph. Lean callers can pass the ordinary
edges of a G2 closure as a graph, or use `closure.exportGraph "has_class"` to
include memberships under a chosen property name.
[SPARQL projection and duplicates](https://www.w3.org/TR/sparql11-query/#modProjection)

| Logic DSL | SPARQL |
|---|---|
| `def StaffMatches(p, o) :=` | `SELECT ?p WHERE {` |
| `OrgGraph(p, "works_at", o) ∧` | `?p ex:worksAt ?o .` |
| `OrgGraph(o, "located_in", "nz");` | `?o ex:locatedIn ex:nz .` |
| | `}` |
| `def StaffInNewZealand(p) := π(p) StaffMatches;` | |
| `#query StaffInNewZealand;` | |

## V1

Use `dsl v1 { … }` for validation. `EmployerPresent` is a unary predicate
over nodes occurring as subjects or objects in the current graph. A bare
term in a formula is a header variable or an existential variable. Formula
atoms use quoted property names. Formulas combine triple membership,
conjunction, implication and existential binding. The antecedent uses the
example's chosen property, `"has_class"`, to select people. The implication
is false exactly when the graph records that `p` is a person and supplies
no employer for `p`. `#validate` reports the assignments that make the named
predicate false. The document validates its recorded graph. Lean callers
can explicitly supply ordinary edges from a G2 closure or export memberships
under the property used by the validation predicate. The comparison assumes
the same people are identified in both graphs.
[SHACL class targets](https://www.w3.org/TR/shacl/#targetClass) · [SHACL minimum count](https://www.w3.org/TR/shacl/#MinCountConstraintComponent)

| Logic DSL | SHACL in Turtle |
|---|---|
| `def EmployerPresent(p) :=` | `ex:EmployerPresent a sh:NodeShape ;` |
| `OrgGraph(p, "has_class", "person_class") →` | `sh:targetClass ex:Person ;` |
| `(∃ o, OrgGraph(p, "works_at", o));` | `sh:property [ sh:path ex:worksAt ; sh:minCount 1 ] .` |
| `#validate EmployerPresent;` | Validate the data graph against this shape. |
