---
type: Research Reference
title: "Query Notation in Textbooks and Implemented Languages"
description: "Compares textbook and implemented query forms, separating projection, conjunction, binding, and result semantics."
tags: ["queries", "syntax", "pedagogy", "relational-calculus", "datalog"]
timestamp: 2026-11-20T07:07:29Z
---

# Scope and reading method

This comparison concerns the [query surface design](../project/surface-language-specification.md#independent-formulas-and-narrow-query-specifications)
for the single-sorted F0/Q1 baseline. The question is which established notations
illuminate answers, conjunction, existential witnesses, and scope. The overview
records the separate [Q1S sorting branch](../project/overview.md#many-sorted-facts-and-queries).

The [side-by-side programs](../project/surface-language-specification.md#surface-examples) show the current DSL
sketches, including the non-query branches of the lineage.

The evidence consists of textbook passages and official language documentation.
It establishes what those sources teach or specify, not comparative learning
outcomes. Textbook precedent is different from an experiment showing that one
notation teaches beginners better.

Examples below adapt the project's people/organizations question to each notation;
they are not copied textbook examples or executed interoperability tests. Assume
suitable relations, predicates, and vocabulary have been declared. Translations
illustrate the positive fragment, with qualifications about each result service.
Those qualifications delimit the comparisons; they do not determine the project's
surface grammar, algorithms, or concrete query semantics.

# Textbook presentations

## Abiteboul, Hull, and Vianu: Foundations of Databases

Chapter 4 introduces five equivalent presentations of conjunctive queries. Its
logic-based section begins with a rule head and comma-separated body, develops
tableaux, and then introduces conjunctive calculus with conjunction and existential
binders. Definitions 4.2.1, 4.2.3, 4.2.6–7 and Proposition 4.2.9 provide the precise
comparison. Thus a single textbook teaches both explicit formula notation and
conventions that leave conjunction or hidden witnesses implicit.

Adapted rule and calculus versions are:

```text
ans(person) ← Works(person, organization), Located(organization, "nz")

{ (person) | ∃ organization,
    Works(person, organization) ∧ Located(organization, "nz") }
```

The first makes the output visible in the head. The second explicitly binds the
hidden witness. A tableau supplies an output tuple and patterns whose repeated
variables connect relation occurrences. These are equivalent presentations of
the selected query family, not competing levels of mathematical legitimacy.

Source: [chapter 4, especially §4.2, printed pp. 37–48](https://lsv.ens-paris-saclay.fr/~goubault/BD/abiteboul-vianu-foundations-of-databases.pdf#page=38).

## Silberschatz, Korth, and Sudarshan: Database System Concepts

The author-hosted online chapter 27, *Formal-Relational Query Languages*, teaches
both tuple/domain relational calculus (§27.1–2) and Datalog (§27.4). Calculus uses
set-builder notation and explicit logical operators. Its Datalog presentation
reads comma as conjunction and uses head/body rules plus `?` queries. These appear
within the same teaching account rather than marking a divide between formal
pedagogy and practical syntax.

The domain-variable calculus is closer to our string-valued variables; the tuple
calculus instead ranges variables over tuples and accesses attributes. Neither
presentation is the exact project-local `query (person) => formula` wrapper.

Source: [online chapter 27](https://www.db-book.com/online-chapters-dir/27.pdf),
printed chapter pp. 1–9 and 11–16. The historical chapter's comments about Datalog's
commercial adoption are not used as evidence about current practice.

## Peter Flach: Simply Logical

The book introduces questions using `?-` and variables, with answers represented
as substitutions (§1.1). Section 2.5 relates clausal notation to predicate logic;
§3.1 then explains the operational selection and search rules of Prolog. This is
textbook pedagogy through a concrete logic-programming notation and its semantic
account, not exclusively through explicit quantified formulas.

Sources: [§1.1](https://book.simply-logical.space/src/text/1_part_i/1.1.html),
[§2.5](https://book.simply-logical.space/src/text/1_part_i/2.5.html), and
[§3.1](https://book.simply-logical.space/src/text/1_part_i/3.1.html).

## Daniel Jackson: Software Abstractions

The author's public [sample chapters](https://softwareabstractions.org/sample-chapters/index.html)
include Appendix B, the Alloy language reference. Its §B.10, printed pp. 291–292,
defines a brace-delimited sequence of constraints as their conjunction. It also
allows a quantified body to be either a single formula after a bar or a sequence
inside braces. The alternatives are explicitly interchangeable.

For example, with `p` already bound and suitable fields, this adapted Alloy formula
uses an explicit existential binder and implicit block conjunction:

```alloy
some o: Organization {
  o in p.works
  NZ in o.located
}
```

Alloy quantifies over an expression and scopes the binder over a block or
formula. The textbook precedent establishes that explicit quantification and
implicit conjunction coexist in a pedagogical logic language.

Source: [Appendix B, §B.10](https://softwareabstractions.org/sample-chapters/appendix-b-language-reference.pdf#page=33).

# Implemented languages

| Language | Answer/output form | Conjunction | Variable handling | Relevant result distinction |
|---|---|---|---|---|
| SQL | `SELECT` list | Join conditions and Boolean `AND` | Table aliases introduce tuple sources; unselected columns are hidden | General SELECT retains duplicates; `DISTINCT` supplies set-like rows |
| Soufflé | Derived relation head, with `.output` directive | Comma in a rule body | Repeated names share values; body-only variables witness output facts | Computes relations, including recursive consequences when rules require them |
| Datomic | `:find` clause | Multiple `:where` clauses are conjoined | `?` marks logic variables; output is separate from intermediate bindings | Positive relational find examples return relations of tuples; other query features need separate analysis |
| SPARQL | `SELECT` list | Triple/group patterns inside braces | `?` marks variables; unprojected variables can supply matches | SELECT can retain duplicate projected solutions; use `DISTINCT` for the comparison |
| Prolog | Top-level goal and reported substitutions | Comma between goals | Uppercase names mark variables; query variables receive answer bindings | Search order and answer multiplicity are operational concerns |
| Alloy | Relation-valued expressions/comprehensions, or predicate parameters for analysis | Explicit `and` or a constraint block | Explicit quantified declarations and lexical scope | Expression evaluation in an instance differs from finding instances satisfying constraints |
| GraphQL | Selection sets describing output fields | No general FOL conjunction interpretation of a selection set | `$` variables are operation inputs | Nested output shape and field execution are central |

## SQL

The project question can be written using ordinary equality joins:

```sql
SELECT DISTINCT w.person
FROM Works AS w
JOIN Located AS l ON w.organization = l.organization
WHERE l.country = 'nz';
```

Projection is explicit; existential witnesses are represented through matching
rows. Assume no nulls and equality matching our exact string comparison. SQL's
larger language is outside this example.

Sources: [SELECT](https://www.postgresql.org/docs/18/sql-select.html) and
[table expressions](https://www.postgresql.org/docs/18/queries-table-expressions.html).

## Soufflé

```text
.decl staff(person:symbol)
staff(p) :- Works(p, o), Located(o, "nz").
.output staff
```

Assume the two input relations are declared. The result head fixes the output;
commas conjoin conditions. Soufflé's basic tutorial obtains answers by computing
and outputting a relation rather than by a separate comprehension expression.
The complete language includes other connectives: a semicolon in a rule body
expresses disjunction, so our proposed semicolons are not borrowed Soufflé syntax.

Sources: [basic example](https://souffle-lang.github.io/simple) and
[rule grammar](https://souffle-lang.github.io/rules).

## Datomic

For a Datomic encoding in which a person's employment is an entity reference and
an organization records its country:

```clojure
[:find ?person
 :where [?person :person/works ?organization]
        [?organization :organization/country "nz"]]
```

This returns person entity identifiers under that encoding. The reference explains
implicit joins and default conjunction, including variables used in conditions
but omitted from the output. The `?` prefix identifies a variable; it is not an
existential quantifier. Projection and clause structure supply the hidden-witness
behavior of the positive fragment.

Source: [query reference, find specifications, variables, implicit joins, and and-clause](https://docs.datomic.com/query/query-data-reference.html).

## SPARQL

Assume a namespace mapping for `ex:` and RDF triples representing the two binary
relations:

```sparql
SELECT DISTINCT ?person WHERE {
  ?person ex:works ?organization .
  ?organization ex:country "nz" .
}
```

Group graph patterns are brace-delimited and combine patterns conjunctively.
Projection hides `?organization` without a separate binder declaration. This is
a positive basic-pattern comparison over a supplied graph; RDF terms, richer
SPARQL operators, and result multiplicities prevent identifying the full language
with our string-based query fragment.

For a Q2 comparison, map `ex:works` and `ex:country` to distinct quoted property
names in the DSL graph. Namespace expansion belongs to the SPARQL example.

Source: [SPARQL 1.1, §5.1–2 and §15.2–3](https://www.w3.org/TR/sparql11-query/).

## Prolog

```prolog
staff(P) :- works(P, O), located(O, nz).
?- staff(P).
```

The helper predicate exposes only `P` in the top-level query. Directly asking both
goals would normally report bindings for both named query variables, so it would
not have the same projection interface. For explicit collection of distinct
answers, Prolog also has:

```prolog
?- setof(P, O^(works(P, O), located(O, nz)), People).
```

The `O^` form explicitly hides `O` from grouping. `setof/3` sorts and deduplicates
answers and inherits `bagof/3`'s behavior of failing when no solution exists.
A database query can instead return an empty set of rows.

The shared Prolog term notation does not erase the distinction between authoring
clauses and submitting goals. SWI-Prolog treats terms entered at the top level
as queries, while source-file clauses supply facts and rules. Adding clauses
interactively uses consultation or assertion. This supports the inspiration of
an interleaved session, without establishing that a bare fact at the query prompt
is automatically an addition to the context.

Sources: [top-level versus source-file input](https://www.swi-prolog.org/FAQ/ToplevelMode.md)
and [adding clauses from the console](https://www.swi-prolog.org/pldoc/man?section=consultuser).

Sources: [setof/3](https://www.swi-prolog.org/pldoc/man?predicate=setof/3),
[bagof/3](https://www.swi-prolog.org/pldoc/man?predicate=bagof/3), and
[Simply Logical's execution account](https://book.simply-logical.space/src/text/1_part_i/3.1.html).

## Alloy

The current [language specification](https://alloytools.org/spec.html), Boolean
expressions and quantified formulas, retains the constraint-block and quantified
body alternatives documented in the textbook appendix. Comprehensions produce
relations; predicate `run` commands instead seek structures satisfying constraints
within the supplied scope. These services must be distinguished when comparing
them with answers over our fixed database.

Alloy's current semicolon operator has a temporal meaning. Its implicit conjunction
uses adjacent formulas, not C-style semicolon termination. The proposed project
block therefore has a semantic precedent without being exact Alloy syntax.

## GraphQL

GraphQL braces delimit selections of requested output fields. Arguments and
operation input variables affect field execution; a selection set does not itself
specify a general conjunction of relational predicates with existential witnesses.
Its surface resemblance is useful for comparing grouping, not evidence of the
same query contract.

Source: [GraphQL September 2025, §2.5–7 and §2.11](https://spec.graphql.org/September2025/).

# Findings for the pending design

The source evidence separates four decisions:

1. How output columns are specified: a head, tuple/comprehension, selection list,
   or substitution interface.
2. How conjunction is written: a connective, punctuation, or adjacent constraints.
3. How hidden witnesses are bound: explicit quantifiers, rule conventions, or
   output projection.
4. How scope is delimited: expression structure, nested blocks, or a declaration's
   defined extent.

These choices are partly independent. An explicit existential binder can coexist
with either explicit connective symbols or implicit block conjunction. The Q1
design uses ordered output variables and explicit witness binders.

An arrow wrapper `query (person) => formula` and a statement block
`query (person) { ∃ organization; … }` are both custom spellings. The surveyed
sources do not establish either as a standard. Alloy is a demonstrated precedent
for explicit binders and implicit conjunction, with quantifier scope attached to
a block or expression. A standalone binder statement would still need its own
defined extent.

The shared Q1 design defines a formula view with `def` and evaluates it with
`#query Name;`. Soufflé's `.output` directive illustrates supplying a relation
name with its projection already specified. A SQL view illustrates keeping the
formula and output columns in a reusable definition. The DSL request uses the
context available at its position in the document. [Soufflé output directives](https://souffle-lang.github.io/directives#output-directive) · [PostgreSQL views](https://www.postgresql.org/docs/18/sql-createview.html)

The evidence supports teaching the correspondence between a concrete query and
its logical meaning. It supplies no basis for claiming that a custom wrapper is
uniquely textbook-pedagogical or has demonstrated superior learning outcomes.
The [surface-language specification](../project/surface-language-specification.md#surface-language-specification) records the
shared surface core and implementation-round choices.
