---
type: Theory Article
title: "Conjunctive Queries"
description: "Develops satisfaction, projection, monotonicity, and existential scope for conjunctive formulas over finite facts."
tags: ["relational-calculus", "conjunction", "existential-quantification", "monotonicity"]
timestamp: 2026-11-25T14:35:41Z
---

# Conjunctive queries

A [finite relational instance](./finite-relational-instances.md) can tell us
whether Alice works at the lab. To find *who* works there, leave the first
position open and ask for the values that make `Works(person, "lab")`
hold. A variable takes its value from an assignment. A constant names the
same object under every assignment.

Now suppose a second relation records where organizations are located.
For Alice to work in New Zealand, we need a fact `Works("alice", org)` and
a fact `Located(org, "nz")` for the same value of `org`. Repeating the
variable expresses the equality of those two positions. If Alice works at
the lab and only the clinic is recorded as being in New Zealand, the two
facts supply different values of `org` and give no answer for Alice. If
the lab is recorded there, its name witnesses the conjunction.
[*Foundations of Databases*, §§4.1–4.2](https://webdam.di.ens.fr/Alice/pdfs/Chapter-4.pdf)

## When does a formula hold?

An atom holds when replacing its variables with their assigned values
produces a recorded fact. A conjunction holds when both parts hold under
the same assignment. An existential formula holds when some value from the
domain, assigned to its bound variable, makes the body hold. This assignment
extends the surrounding one inside the body. If the variable already has a
value, the inner binding takes precedence there. An occurrence outside
that binder's scope still uses the surrounding value.
[*Foundations of Databases*, §4.2, Definition 4.2.6 and the satisfaction clauses](https://webdam.di.ens.fr/Alice/pdfs/Chapter-4.pdf#page=9)

The *active domain* of an instance is the set of constants that occur in
its recorded tuples. Using it as the quantifier range gives a finite search.
A literal in a formula still denotes its named object. Its presence in the
formula adds no recorded tuple or candidate to the domain. With this
choice an existential formula over an empty active domain is false even
if its bound variable is unused. For example, if the only recorded fact is
the zero-argument fact `Ready()`, then `Ready()` is true and
`∃ object, Ready()` is false. This convention specifies evaluation on
the finite input. The textbook calculus defines satisfaction over a
larger domain of constants and discusses how to restrict its search.
[*Foundations of Databases*, §4.2](https://webdam.di.ens.fr/Alice/pdfs/Chapter-4.pdf#page=10)

## Which values belong in the answer?

In `∃ org, Works(person, org) ∧ Located(org, "nz")`, the occurrences
of `org` are bound. The occurrence of `person` is free, so reporting
answers requires choosing a value for it. For each output tuple, assign
its values to the output variables in the order specified by the query
and ask whether the formula holds. This gives a set of tuples. Alice at
two qualifying organizations gives one tuple for Alice because each
witness makes the same formula true for the same output assignment.
Projecting onto the requested variables keeps only their values.
[*Foundations of Databases*, §4.2, Definition 4.2.7](https://webdam.di.ens.fr/Alice/pdfs/Chapter-4.pdf#page=9)

A closed formula has no free variables, so it can be checked starting
from the empty assignment. A query with zero output positions has just
one candidate, the empty tuple. It returns a singleton containing that
tuple when its body holds and the empty set otherwise.
[*Foundations of Databases*, §4.2, yes-no queries](https://webdam.di.ens.fr/Alice/pdfs/Chapter-4.pdf#page=6)

## What can more facts change?

Hold a formula and its assignment fixed while some facts are added. An
atom that held still has its supporting tuple. A conjunction that held
still has two true parts. An existential that held had a witness from the
old domain. Every value in the old active domain still occurs, so that
witness is still a candidate, and the body under that same assignment
continues to hold by the same argument. These cases give an induction on
the formula. Output tuples also stay eligible when the active domain grows.
Thus every old answer remains an answer, though additional tuples can
qualify. This property is called *monotonicity*.
[*Foundations of Databases*, §4.2, Proposition 4.2.2 for rule-based queries](https://webdam.di.ens.fr/Alice/pdfs/Chapter-4.pdf#page=6)

## When can an existential binder move?

Consider `(∃ x, P) ∧ Q`. If `x` has no free occurrence in `Q`, the
formula is equivalent to `∃ x, P ∧ Q`. Truth depends only on the values
assigned to free variables. In the forward direction a witness for
`P` leaves `Q` true because updating the assignment at `x` changes
none of the values that `Q` reads from it. In the reverse direction
the witness establishes `P`, and `Q` remains true when we return to
the outer assignment. Both directions use an existing witness, so the
argument also applies to the empty active domain. This law is one step
toward a form with existential binders followed by a conjunction of atoms.
[*Foundations of Databases*, §4.2, Lemma 4.2.8](https://webdam.di.ens.fr/Alice/pdfs/Chapter-4.pdf#page=11)

If `x` occurs free in `Q`, moving the binder can capture that
occurrence. Suppose Alice works at the lab and only the clinic is
recorded as being in New Zealand. Under an assignment giving `org` the
value `"clinic"`, `(∃ org, Works("alice", org)) ∧ Located(org, "nz")`
holds. The lab witnesses the left conjunct and the outer assignment
supplies the clinic on the right. After moving the binder, both atoms
must hold at the same value of `org`. Neither organization meets both
conditions.
