---
type: "Reading Guide"
title: "Reading PLAI for Logic DSL Design"
description: "Provides supplementary chapter-by-chapter reading priorities for PLAI 3.2.5, with revisiting triggers from the language lineage."
resource: "https://www.plai.org/3/5/plai-v325.pdf"
tags: ["reading-guide", "plai", "language-design", "logic-dsl", "lean"]
timestamp: 2026-11-18T05:37:38Z
---

# Scope and edition

This guide supplies supporting language-design background for a reader comfortable
with Lean developing the [logic-language lineage](../project/overview.md#language-lineage).
The language-specific [source catalog](./logic-languages.md) guides domain semantics.
Use the priorities below as revisiting aids after a first read, rather than
requirements to repeat before starting implementation. The guide follows Shriram
Krishnamurthi's *Programming Languages: Application and Interpretation*, third
edition, **version 3.2.5 (2025-07-14)**, linked from the [author's site](https://www.plai.org/).
The [PDF](https://www.plai.org/3/5/plai-v325.pdf) has 232 PDF pages.

The book uses unnumbered chapter titles. The tables cover every substantive
chapter, plus front matter and the closing page; part-divider pages are omitted.
Page ranges use the **printed page numbers**. Chapter-title links open the matching
PDF page: printed p. 21 is PDF page 22. Other editions may have different pagination.

The chapter list and pagination were checked against the PDF contents. Priorities
are project-specific recommendations based on those contents and targeted reading,
including scope/closures, macros, judgments, safety, relations, continuations, and
the closing recommendations. They are not the author's prescribed reading plan.

# What transfers to logic DSLs

The transferable foundations are shared language-design problems: representing syntax,
giving it a meaning, specifying name ownership and scope, separating static checks
from interpretation, and preserving meaning while translating surface constructs.
Lean gives us implementation facilities; we still have to design these contracts.

For a declarative logic language, the semantic result may be a predicate or relation
under an interpretation, rather than a value computed by a conventional evaluator.
A Lean definition returning `Prop` can specify meaning without providing a decision
procedure for satisfiability or entailment. Likewise, a search procedure needs an
account of how its answers relate to the intended semantics.

This makes the early representation, evaluation, scope, macro, and judgment chapters
valuable even before the explicitly relational material. Read evaluator examples
as exercises in defining a language precisely, then ask how their representation
and recursive structure transfer to our semantic definitions.

The implementation route begins with finite facts and conjunctive queries
(F0/Q1). Q1 introduces query-local variables, P1 develops substitution and search,
and M1 introduces explicit quantifiers. These language needs determine when scope
or control material becomes useful; see the [roadmap](../project/roadmap.md).

# Reading-depth key

- **Deep**: read the prose and code, predict examples before checking them, and work
  the relevant exercises until you can explain the design decision independently.
- **Read**: read the chapter and trace a representative example. Skip repetitive
  implementation boilerplate once you understand its role.
- **Targeted**: read the named conceptual sections carefully; skim the rest.
- **Skim**: survey the distinctions and examples; retain the question the chapter
  answers so you can return when the project needs it.
- **Defer**: optional for the current route. Revisit when the stated trigger arises.

Timing and depth are separate: revisit a topic when the relevant language needs
it. A familiar Lean feature is a reason to move quickly through host syntax,
not to skip the problem of specifying that feature for another language.

# Orientation

| Chapter | Printed pages | Recommended thoroughness | Application to this project |
|---|---|---|---|
| [Preface](https://www.plai.org/3/5/plai-v325.pdf#page=8) | 7–10 | Read | Use this to frame the book as a study of language features and their interactions. Learn the AST-and-recursive-processing implementation pattern; familiarity with Lean alone does not replace this design perspective. |
| [Acknowledgments](https://www.plai.org/3/5/plai-v325.pdf#page=12) | 11–12 | Optional | No prerequisite for the project; read for context if interested. |
| [Teach Yourself SMoL](https://www.plai.org/3/5/plai-v325.pdf#page=15) | 14 | Targeted | Try enough tutor examples to check your understanding of scope, state, and evaluation. Spend time on surprising results; routine host-programming exercises can be skimmed. |

# Evaluation

| Chapter | Printed pages | Recommended thoroughness | Application to this project |
|---|---|---|---|
| [Evaluation on Paper](https://www.plai.org/3/5/plai-v325.pdf#page=17) | 16–20 | Deep | Trace examples by hand and understand substitution and evaluation context. Ask which step belongs to the object language and which is performed by its interpreter. This distinction also matters for a DSL with declarative meaning. |
| [Representing Arithmetic](https://www.plai.org/3/5/plai-v325.pdf#page=22) | 21–26 | Deep | Work the abstract-syntax examples. Be able to design an AST independently of concrete punctuation and grouping. Adapt one example to a concept constructor rather than reproducing arithmetic boilerplate. |
| [Evaluating Arithmetic](https://www.plai.org/3/5/plai-v325.pdf#page=28) | 27–30 | Deep | Build or trace one complete structural recursion with tests. Then trace how conjunctive-query satisfaction uses variable assignments and database relations. A semantic specification need not compute a truth value or run a solver. |
| [Parsing: From Source to ASTs](https://www.plai.org/3/5/plai-v325.pdf#page=32) | 31–36 | Read | Understand the representation boundary and trace one parse. Study enough S-expression machinery to follow the example; our Lean grammar will do that frontend job differently. Preserve the distinction between parsed syntax and semantic AST. |
| [Evaluating Conditionals](https://www.plai.org/3/5/plai-v325.pdf#page=38) | 37–45 | Read | Practice comparing alternative meanings for the same surface form. Pay particular attention to the distinction between expressions and resulting values. Treat truthiness as a case study, not a policy to import into a logic language. |
| [Evaluating Local Binding](https://www.plai.org/3/5/plai-v325.pdf#page=47) | 46–56 | Deep before Q1/M1 | Read it now for environments and lexical scope; revisit its binding exercises before introducing object-language variables. Separate a declaration context that records symbol sorts from a valuation assigning meanings or values to variables. |
| [Evaluating Functions](https://www.plai.org/3/5/plai-v325.pdf#page=58) | 57–68 | Read; revisit for P1/M1 | Trace the lexical-scope and closure examples, especially cases where a value escapes its definition site. Do not skim merely because Lean has lambdas. Later, use the examples to test your own account of captured context and binding. |

# Syntactic sugar

| Chapter | Printed pages | Recommended thoroughness | Application to this project |
|---|---|---|---|
| [How SMoL Becomes Large](https://www.plai.org/3/5/plai-v325.pdf#page=71) | 70–77 | Deep | Work at least one expansion and its evaluation-behavior example. Ask which surface constructs deserve core constructors and which can lower to existing ones. Keep a separate DSL semantic representation even when the host offers convenient syntax rewriting. |
| [More on Macros](https://www.plai.org/3/5/plai-v325.pdf#page=79) | 78–83 | Deep | Prioritize the capture, hygiene, and macro-hazard examples. Explain what names and evaluation behavior a transformation preserves. Relate these to Lean syntax transformations, while keeping host hygiene distinct from object-language substitution. |

# Objects

| Chapter | Printed pages | Recommended thoroughness | Application to this project |
|---|---|---|---|
| [A Standard Model of Objects](https://www.plai.org/3/5/plai-v325.pdf#page=86) | 85–96 | Skim; deepen if needed | Take the lesson that a familiar feature can be assembled from smaller mechanisms. Detailed class/object encodings can wait. A description-logic concept called a class does not thereby need an object-oriented class implementation. |
| [What Else do Objects Have?](https://www.plai.org/3/5/plai-v325.pdf#page=98) | 97–107 | Defer | Return if a later DSL genuinely models dispatch, extensible records, object behavior, or traits. The language lineage does not require object-oriented inheritance semantics. |

# Types

| Chapter | Printed pages | Recommended thoroughness | Application to this project |
|---|---|---|---|
| [Introduction to Types](https://www.plai.org/3/5/plai-v325.pdf#page=110) | 109–114 | Deep | Learn to read and formulate judgments rather than relying only on the host type checker. Write an object-language judgment describing which sort of expression is valid, and state the meaning of its assumptions. |
| [Growing Types: Division, Conditionals](https://www.plai.org/3/5/plai-v325.pdf#page=116) | 115–122 | Deep | Prioritize the sections on axioms/rules, judgments/errors, and where typing differs from evaluation. Apply that separation to parsing, vocabulary checks, host escapes, and semantic inconsistency; these are different diagnostic responsibilities. |
| [Growing Types: Typing Functions](https://www.plai.org/3/5/plai-v325.pdf#page=124) | 123–132 | Read; revisit for Q1/M1 | Trace how a judgment uses and extends a context; read the assume/guarantee discussion carefully. The general function and recursion machinery is useful background, but our first DSL need not acquire those features. |
| [Safety and Soundness](https://www.plai.org/3/5/plai-v325.pdf#page=134) | 133–145 | Targeted | Read the safety framing and Soundness section carefully; skim the explicit-memory implementation and revisit it for runtime work. State the particular guarantee a proposed DSL check would establish. Lean accepting the implementation does not itself establish that guarantee. |
| [Type Inference](https://www.plai.org/3/5/plai-v325.pdf#page=147) | 146–150 | Skim, with a revisit if Q1S infers sorts | Understand the distinction between checking a supplied sort and solving for an unknown one. Distinguish inference variables from binders and from logic-programming query variables. |
| [Algebraic Datatypes](https://www.plai.org/3/5/plai-v325.pdf#page=152) | 151–155 | Read | Use your Lean knowledge to move quickly through familiar syntax. Concentrate on the design consequences of representation and elimination, and ask which invalid DSL shapes the datatype rules out versus which still require a contextual check. |
| [Union Types and Retrofitted Types](https://www.plai.org/3/5/plai-v325.pdf#page=157) | 156–165 | Skim; mostly defer | Keep the lesson that static rules must fit the language people actually use. Detailed retrofitting examples can wait for heterogeneous or partially checked DSLs. Relation union is a semantic operation and does not require a host-language union type. |
| [Nominal Types, Structural Types, and Subtyping](https://www.plai.org/3/5/plai-v325.pdf#page=167) | 166–171 | Read selectively | Understand the design distinctions, especially identity and substitutability. Use them to question any proposed relationship between language fragments. A file import, AST embedding, concept subsumption, and host subtyping need separately stated contracts. |
| [Gradual Typing](https://www.plai.org/3/5/plai-v325.pdf#page=173) | 172–177 | Defer; skim boundaries if useful | Return for a language that mixes checked and unchecked fragments or crosses dynamic interfaces. Typed host splicing alone is not a reason to build a gradual type system. Consider its boundaries only when the DSL has that requirement. |

# Non-standard models

| Chapter | Printed pages | Recommended thoroughness | Application to this project |
|---|---|---|---|
| [Relations](https://www.plai.org/3/5/plai-v325.pdf#page=180) | 179–185 | Deep after the evaluation/type foundations | Work the relation and rule examples; trace a query with multiple answers and the encoding of a static rule. Compare specifying a relation with choosing a procedure to search it. Use Datalog closure and Horn-clause search as the motivating applications. |
| [Generators](https://www.plai.org/3/5/plai-v325.pdf#page=187) | 186–192 | Targeted for P1 search | Trace a suspension and resumption to identify the saved computation and environment. This is useful intuition for continuations and future search interfaces. Keep runtime suspended execution distinct from an elaborator processing the rest of a statement block. |
| [Laziness](https://www.plai.org/3/5/plai-v325.pdf#page=194) | 193–202 | Targeted; deepen for an evaluator or search engine | Read the evaluation-strategy distinctions and enough examples to predict when work occurs. Detailed caching and space behavior can wait. A declarative AST with a model-theoretic meaning does not automatically need either a lazy or eager execution strategy. |
| [Control on the Web](https://www.plai.org/3/5/plai-v325.pdf#page=204) | 203–216 | Targeted if search/control needs it | Use the web examples to reconstruct a continuation as the remaining computation, including its interaction with saved context and state. Web APIs are incidental. Relate this to runtime search control if P1 needs it; study continuation-aware elaboration only if an actual DSL construct needs that mechanism. |
| [Reactivity](https://www.plai.org/3/5/plai-v325.pdf#page=218) | 217–230 | Defer | Return for incremental analyses, live queries, or reactive rules. A later implementation of Datalog-style fixed points or incremental reasoning would need its own semantics and algorithm assessment; do not infer that design directly from this chapter. |

# Closing perspective

| Chapter | Printed pages | Recommended thoroughness | Application to this project |
|---|---|---|---|
| [What’s Next?](https://www.plai.org/3/5/plai-v325.pdf#page=232) | 231 | Read briefly | Use the further-study directions when a concrete need for formal semantics or metatheory appears. PLAI is a practical conceptual foundation for this project, not a complete account of logic-language semantics or verified language design. |

# Revisiting the book by language need

1. **Facts and queries (F0/Q1):** revisit representation, parsing, syntactic sugar,
   local binding, and context-based judgments as needed. Keep the distinction
   between query variables, declared predicate symbols, and host names explicit.
   In the [Q1S branch](../project/overview.md#many-sorted-facts-and-queries), revisit
   typing judgments when specifying how argument sorts constrain query variables.
2. **Rules and search (D1/D2/P1):** use Relations for the distinction between
   specifying and searching a relation. Learn fixed-point and SLD semantics from
   the [logic-language sources](./logic-languages.md). Revisit Generators or Control
   on the Web only when their control ideas help explain the chosen search engine.
3. **Relational formulas (R1/M1):** revisit substitution, lexical scope, and contexts
   when implementing quantifiers. Select the object-language binding representation
   for the operations this language needs; functional closures are one example,
   not a universal representation for quantified syntax.
4. **Ontologies and graph languages (O1/O2/G1/G2/Q2/V1):** return to representation,
   judgments, and diagnostic boundaries where useful. Their different accounts of
   entailment, query answers, and validation need the domain sources; the book's
   conventional evaluator examples do not determine these contracts.

# How to use the exercises

Learn enough Racket/Plait notation to follow the examples. For a recommended deep
chapter, trace the original example before adapting it; changing host languages too
soon can obscure the phenomenon being demonstrated. Use the book's tools when the
behavior is surprising. The author's site also recommends its SMoL tutor as preparation.

You do not need to port the entire book to Lean or add its exercises to this project.
A small scratch interpreter, a paper derivation, or a counterexample often provides
the intended practice. For high-priority topics, make a compact transfer note:

- What is the language-design question?
- Which choices lead to observably different behavior?
- Which phase owns that choice: grammar, elaboration, static checks, or semantics?
- Which part transfers to a logic DSL, and which part is specific to this example?

Useful checkpoints are being able to design a small AST without punctuation nodes,
trace a lexical-scope example that defeats a naive environment implementation,
explain a capture hazard, formulate a context-dependent sort check, and distinguish
semantic truth from a particular search procedure's answer. If using continuations
for search, also explain the suspended computation and context being retained.

# Limits of the route

Treat relation-oriented programming as one family of languages, not a template that
all logic-based modeling languages must follow. Ontology semantics, a first-order formula language,
and a relational query language can share frontend techniques while requiring
quite different semantic and execution contracts.

PLAI does not replace focused study of binding representations, elaboration correctness,
logic-specific proof/search procedures, or their soundness and completeness properties.
Its closing page points toward further semantics and type-theory texts. Choose that
follow-up once a concrete language-design question calls for it; no additional book
is a prerequisite for starting the high-priority route above.

# Citations

[1] [PLAI 3.2.5, author's PDF](https://www.plai.org/3/5/plai-v325.pdf) — chapter titles,
pagination, and the material assessed for this guide; see its contents on printed
pp. 1–5 and closing recommendations on p. 231.
[2] [PLAI author's site](https://www.plai.org/) — edition link, tools, and preparation.
