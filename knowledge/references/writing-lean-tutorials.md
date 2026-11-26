---
type: Reading Guide
title: "Writing a Lean Tutorial That Builds a Language"
description: "Uses worked passages from two official Lean books to guide the progression of ideas, proofs, and examples in the teaching library."
tags: ["lean", "pedagogy", "language-design"]
timestamp: 2026-11-26T07:02:06Z
---

# Writing a Lean Tutorial That Builds a Language

A reader can understand every declaration in a file and still have no idea
how anyone came to write it. When drafting a tutorial, start with a decision
the reader will learn to make. What must this language express? What information
must its representation preserve? Answering those questions gives the reader a
reason to inspect the first Lean definition.

## How the Lean books carry an idea forward

In *Functional Programming in Lean*, an arithmetic evaluator needs a result
type. The authors have already shown how to build an expression whose divisor
works out to zero. The reader can therefore see why returning an integer poses
a problem. An evaluator returning `Option Int` handles that expression, and
running it gives `none`. Someone seeing that result would like to know what
went wrong, which gives the reader a reason to consider `Except`. The same expression
does work twice. First it motivates a design decision, then its observed
result motivates the next one. [Arithmetic in Monads](https://lean-lang.org/functional_programming_in_lean/Monads/Example___-Arithmetic-in-Monads/)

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

## Writing an increment in this project

Teach each language increment in the library that implements it. Introduce
each project dependency before a teaching module imports it. Assume ordinary
Lean and basic tactics. Introduce metaprogramming as each language construct
needs it. Before introducing a chapter's abstract syntax tree (AST), say
what someone can express in that chapter. Once the reader knows
which parts a construct must retain, show its representation. Then give it a
surface spelling and follow one written form back to the parts just introduced.
[Project overview](../project/overview.md#developing-a-fragment)

For example, F0 records facts about named relations. A fact must identify the
relation and preserve the order of its arguments. An employment example makes
the second requirement concrete. Exchanging the person and organization changes
the claim. The reader has a reason to look for an ordered list of arguments in the AST and can
predict where each argument of a written fact will go. Finish F0 by showing
what checking one fully supplied atom establishes.

When a section introduces a construct, name it and explain what need it
serves before asking the reader to follow a particular example. In Q1 a
formula expresses a condition on the facts. Chapter 1 can check whether
a ground atom has been asserted. We now want to express conditions that
require several atoms to hold for the same choice of a value. That is a
reason to introduce formulas regardless of which relations a reader cares
about.

Then put the idea to work. In the staffing formula, try a workplace in
the employment atom and carry that very value into the location atom.
This illustrates what conjunction and binding contribute to the condition.
Once the reader can explain the whole formula, take it apart to see what
its Lean representation must preserve.

Apply the same reasoning between sections and between code blocks.
For instance, once a grammar fixes the scope of a binder, the reader can
see which occurrences it encloses. A variable outside that scope still
needs a source for its value. That gives a reason to consult the view
header during elaboration. A transition can be this short when the reader
already has the example in mind.

Give a Lean technique as much space as its role in that argument warrants.
Explain a quotation pattern where the reader first needs to recover parts
of a written fact. For a proof, state the logical claim in ordinary language
and identify the step that makes it hold for every allowed input. Familiar
tactics can be brief. A calculation on one set of facts can motivate the claim
and give the reader a prediction to check.

## Making examples recognizable in the source

Build the AST bottom-up as each construct needs a representation. Use a
`structure` for a node with one constructor and consider an `inductive` for
a category with several. Introduce a type parameter when the language needs it.

Use plain `#eval` to demonstrate computed values. An adjacent comment gives
the expected output, and a derived `Repr` makes AST values inspectable. When
a transformation takes several steps, name the intermediate values that
help readers follow it. Use `xs.map f` when a forwarding lambda would add
no information.

Use an anonymous `example` for a one-off illustration, with any one-use
sample data bound inside it. When several demonstrations share a named value
such as `employmentFact`, put the value and its demonstrations together
between `namespace Examples` and `end Examples`. Close the block before the
next implementation declaration. A lone `private def` restricts access to a
name but leaves the reader to infer where the demonstration ends. Keep the
dependency pointing from the example to the implementation so that skipping
the example leaves the construction intact.

On a final read, skim just the prose between code blocks. At each transition,
try to say what the reader now knows and what question is still open. If the
only answer is “the next definition handles queries,” return to the preceding
fact or result and identify exactly what the reader still cannot express.
Then scan the Lean declarations on their own. A reader should be able to
locate the implementation, recognize each example's boundaries, and rejoin
the argument after it.
