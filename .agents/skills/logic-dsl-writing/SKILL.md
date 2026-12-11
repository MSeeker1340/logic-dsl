---
name: logic-dsl-writing
description: Plan, draft, revise, and discuss a Logic DSL tutorial chapter when the user selects the writing pass. Includes independent first-reader review.
---

# Writing a Lean Tutorial That Builds a Language

Work directly with the user on the selected chapter. Start with the checked
revision, phase record, reader background and preceding sections.

A reader can understand every declaration in a file and still have no idea
how anyone came to write it. When drafting a tutorial, start with a decision
the reader will learn to make. What must this language express? What information
must its representation preserve? Answering those questions gives the reader a
reason to inspect the first Lean definition.

## Introducing a concept

1. **Start with the concept.** Name it, define it using the reader’s
   existing vocabulary, and state its role in the language. Assume ordinary
   Lean, basic tactics, and informal reasoning with connectives and
   quantifiers. Introduce unfamiliar formal notation at first use.
2. **Identify the design decision.** Explain what the construct lets us
   express or check and what information its representation must preserve.
   Ground this explanation in the semantics and the preceding definitions.
3. **Choose an example for the distinction it reveals.** Decide what the
   reader should notice, then choose the smallest case in which it matters.
   Work through the decisive step. If two interpretations seem plausible,
   vary one detail that makes their results differ. Use what the reader
   observed to explain a design choice or justify the next step.
4. **Connect sections through what remains to be explained.** Identify
   the result the reader can now rely on and the question it leaves open.
   Open the next section by addressing that question. Within a section,
   apply the same test before introducing a definition or lemma. Which
   part of the argument now calls for it? When the connection is already
   clear, go straight to the definition or proof.

## How the Lean books carry an idea forward

In *Functional Programming in Lean*, an arithmetic evaluator needs a result
type. The authors have already shown how to build an expression whose divisor
works out to zero. The reader can therefore see why returning an integer poses
a problem. An evaluator returning `Option Int` handles that expression, and
running it gives `none`. Someone seeing that result would like to know what
went wrong, which gives the reader a reason to consider `Except`. Following one expression through both evaluators lets
the reader see exactly what information each result type preserves. [Arithmetic in Monads](https://lean-lang.org/functional_programming_in_lean/Monads/Example___-Arithmetic-in-Monads/)

The chapter on tail recursion shows how much explanation can come *after*
a definition. It traces the sum of `[1, 2, 3]` until the reader can see the
additions waiting for recursive calls to return. It then traces the same list
with a running total. Both computations produce six. Looking at the
intermediate steps explains what the accumulator buys. Use a trace when the
final answer alone would conceal the very distinction the example teaches.
[Tail Recursion](https://lean-lang.org/functional_programming_in_lean/Programming___-Proving___-and-Performance/Tail-Recursion/)

In *Theorem Proving in Lean 4*, the passage from enumerations to products and
sums changes one thing the reader already understands. An enumeration's
constructors select cases. Giving a constructor arguments lets a case carry
data. The authors then ask what a function consuming a pair can do with its
two fields, which leads directly to the projections. The chapter also explains
how a namespace called `Hidden` lets it define teaching versions of types
whose names Lean already provides.
[Inductive Types](https://lean-lang.org/theorem_proving_in_lean4/Inductive-Types/)

## Planning the reading order

Open the proposed reading order with the chapter’s conceptual motivation.
In terms the reader knows from the preceding chapters, explain what they
can already express or establish, what question this leaves open, and how
the new concept addresses it. For each section, carry that argument forward
to the next language or implementation decision. Then choose a checked
example or proof that lets the reader examine the decision.

Read the outline once with the worked examples omitted. Can the reader
still explain why the chapter introduces its central concept and why one
section leads to the next? If removing a sample query, calculation, or
output also removes the motivation, supply the missing argument before
requesting review. Present the reviewed reading order to the user for
approval before drafting.

Write the tutorial from the point of view of the author and reader designing
the language together. Explain the design choice the implementation makes.
Where another design would also work, explain what each
choice would let the modeler express, check, or discover. For instance,
inferring a relation's arity from its first use saves a declaration. Wanting
to catch a missing argument even on that first use gives us a reason to
declare the positions in advance.

In the worked example, pose a question that readers can answer by hand
using the concept just introduced. People and organizations provide examples for
relational queries, and directed graphs provide examples for reachability.
A comparison with a familiar language helps pin down the expected answer.
For instance, comparing a query with SQL requires specifying whether two
matches that produce the same row count once or twice.
[Side-by-side examples](../../../knowledge/project/surface-language-specification.md#surface-examples)

## Writing an increment in this project

Use the language of the logic and the example to explain query results.
Reserve database terminology for a dedicated section once a language family
covers most of SQL's query expressiveness. In that section, connect the DSL's
constructs and semantics to practical database engineering.

Teach each language increment in the library that implements it. Introduce
each project dependency before a teaching module imports it. Assume ordinary
Lean and basic tactics. Introduce metaprogramming as each language construct
needs it. Before introducing a chapter's abstract syntax tree (AST), say
what we want the language to express. Once the reader knows which parts a
construct must retain, show its representation. When introducing surface
syntax, let the reader work through the choice with the designer. What
problem does the existing language leave open? What do we want a written
example to mean, and what does that require from the grammar? Two
groupings can give a binder different scopes, which gives us a reason
to admit parenthesized formulas. The same approach applies to
implementation and proofs. A recursive call or induction hypothesis
enters the narrative when the structure of the problem calls for it.
[Reader background](../../../knowledge/project/overview.md#reader-background)

For example, F0 records facts about named relations. A fact must identify the
relation and preserve the order of its arguments. An employment example makes
the second requirement concrete. Exchanging the person and organization changes
the claim. The reader has a reason to look for an ordered list of arguments in the AST and can
predict where each argument of a written fact will go. Finish F0 by showing
what checking one fully supplied atom establishes.

Give a Lean technique as much space as its role in that argument warrants.
Explain a quotation pattern where the reader first needs to recover parts
of a written fact. For a proof, state the logical claim in ordinary language
and identify the step that makes it hold for every allowed input. Familiar
tactics can be brief. A calculation on one set of facts can motivate the claim
and give the reader a prediction to check.

## Making examples recognizable in the source

Work with the executable examples and outputs checked in the implementation
pass. Introduce the input, let readers predict the result, then explain the
step that accounts for it. Help them recognize where each example ends and
where the construction resumes. When an example would need different code
to support a claim, discuss the issue with the user and record the proposed implementation change.

## Writing for the HTML tutorial

Follow the rendered presentation of [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/Dependent-Type-Theory/#simple-type-theory).
Put exposition between Lean listings, keep code comments in the listings,
and show checked results in output blocks below the relevant code.

The official tutorial authors prose in Verso chapter documents and puts
examples in fenced Lean blocks that its build extracts and checks. Here
the compilable library modules are the chapter source. Keep definitions,
proofs, and executable examples directly in those modules. Write the
chapter narrative in Lean's `/-! ... -/` module doc comments, which the
renderer turns into prose between listings.

Keep the Lean source and the rendered chapter readable on their own.
Use `--` for brief implementation notes, `/- ... -/` for longer code
comments, and `/-- ... -/` for declaration documentation. All three
appear as written in the monospaced code listings.

The book renders the library modules in chapter order. Use
`includeTutorial` in `Book.lean` for each section of a finished teaching
chapter, following F0 and Q1. This omits imports and setup commands such as
`set_option doc.verso` from the HTML. Preview the rendered chapter and
check that its sections open with the teaching prose and that the
checked outputs still appear below their examples.

A `#` heading in a module doc comment starts a subsection under its
section title. Use prose for transitions between modules. For a shared
utility, explain its role for the caller and point interested readers
to the Utilities appendix. In `Book.lean`, chapter prose, heading text,
and the choice of tutorial rendering are editable. The module list and
order, imports, options, examples, and proofs belong to the
implementation pass.

Compare the source diff with the supplied revision. Changes in chapter
modules should be reader-facing text. In `Book.lean`, also check that any
rendering changes preserve the included modules and their order.
Review the finished chapter against the checked implementation revision
and report the review outcome.

## Independent reader review

Automatically delegate the outline and each completed section to the configured
`reviewer` in a fresh thread without the author conversation. Supply the exact
version, its lead-in, reader background, and the prerequisites available at
that point in the book. If a source is inaccessible, supply the passage.
Ask the reviewer to state the chapter’s motivating question in the reader’s
vocabulary and identify the passage that establishes it before the first
worked example. If the passage is missing, revise the opening. The reviewer
also follows the reader's route and returns its concept map.

Decide which findings warrant revision. Locate the earlier explanation when
it already supplies a prerequisite. Recheck revisions that change what the
reader must infer, giving the reviewer the revised passage and affected
dependencies. Continue discussing wording and design directly with the user.

[Browser preview](../../../README.md#read-the-book-in-a-browser) ·
[Renderer comparison](../../../knowledge/references/lean.md#literate-tutorial-renderers)
