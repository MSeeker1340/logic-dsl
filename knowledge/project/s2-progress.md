---
type: Module Plan
title: "Conjunctive Queries"
description: "Records the second chapter's reading order, query contract, and verified examples and proofs."
tags: ["q1", "conjunctive-queries", "tutorial"]
timestamp: 2026-11-27T09:25:00Z
---

# Conjunctive queries

S1 checks whether a ground atom has been asserted. S2 introduces
formulas for conditions that combine several atoms and bind a variable
across them. The running example is the
[relation definition in the surface specification](./surface-language-specification.md#facts-and-conjunctive-queries).
The [Q1 library entry point](../../LogicDsl/Logics/Relational/Q1.lean)
lists the six executable teaching modules in book order.
The [theory of conjunctive queries](../theory/conjunctive-queries.md)
gives the satisfaction clauses, the argument for monotonicity, and the
condition for moving an existential binder.

## The chapter's final program

```lean
dsl {
  def Works(person, org);
  def Located(org, country);
  Works("alice", "lab");
  Works("ben", "clinic");
  Located("lab", "nz");
  def StaffInNewZealand(person) :=
    ∃ org, Works(person, org) ∧ Located(org, "nz");
  #query StaffInNewZealand; -- [{person: "alice"}]
  #check ∃ person, Works(person, "lab"); -- true
  Works("bob", "lab");
  #query StaffInNewZealand; -- [{person: "alice"}, {person: "bob"}]
}
```

Alice's employment and location facts agree on `"lab"`. Ben works at the
clinic, which has no recorded New Zealand location. Bob qualifies once his
employment fact is visible. The query reports their names in the `person`
field and keeps the matching organization local to its formula.

The [executable document](../../LogicDsl/Logics/Relational/Q1/Document.lean)
reports the answers shown above.

## Approved book structure

As in S1, each section is the prose and executable examples from one Lean
file. The chapter lives in `LogicDsl/Logics/Relational/Q1/` and follows
S1's sequence of representation, grammar, elaboration, meaning, and
document execution. A sixth section uses the completed evaluator to
prove a law about formulas.

### 1. From ground atoms to formulas — `AbstractSyntax.lean`

Motivate formulas by the need to combine atomic tests and bind local
variables. The staffing query illustrates both requirements through its
two atoms and their shared workplace. Use the same query to illustrate
how terms mix fixed and assigned arguments and how the formula tree
captures the shared witness.
Inspect the free names before and after binding. Substitute a constant
for a free variable to instantiate the staffing condition, and use a
shadowed name to show where substitution stops. The next section gives
these trees a grammar.

### 2. Writing terms and formulas — `Grammar.lean`

Give terms, atom applications, conjunction, grouping, and existential
binding their syntax rules. Start from the tree in section 1 and predict
how the parser groups `∃ org, Works(person, org) ∧ Located(org, "nz")`.
Compare it with a parenthesized variant where the binder reaches only the
first atom. Check that both formulas parse, and show how a missing comma
or operand breaks the syntax. How can we tell whether an occurrence of
`org` in a parsed formula has a binder?

### 3. Elaborating terms and formulas — `Elaboration.lean`

Start from F0's interface for elaborating an atom. Use the two parses
from section 2 to motivate a formula context that adds variable scope
to F0's signature context. Build term and formula elaborators with the
same context-and-syntax interface. Then trace the recursive calls that
carry scope and explain why syntax size decreases. The Utilities
appendix gives the proof behind the syntax-size lemma. Compare
the two parses with `person` supplied explicitly, and demonstrate an
arity error separately. An elaborated formula can now be checked
against a particular set of facts.

### 4. Finding witnesses and answers — `Evaluation.lean`

Try Alice and Ben by hand using the same facts as the final program.
Build an assignment from variables to values and take candidate values
from the constants in the visible facts. For an atom, substitute the
object names directly into an F0 ground atom and use S1's membership
test. For a conjunction, pass the same assignment to both sides.
For an existential, try extending the
assignment with each candidate. Prove that extending the assignment
agrees with substituting the candidate into the body. Use that evaluator to keep the output
tuples that satisfy the body. Give Alice two qualifying workplaces in
an executable example and predict one answer. Prove by induction
on formulas that adding facts preserves truth under a fixed assignment,
including the empty assignment used by a closed check. The proof reuses
the old witness in the existential case. The runner still needs to
decide which fact set to pass to the evaluator.

### 5. Querying a defined relation as facts change — `Document.lean`

Extend S1's document loop with relation definitions and formula checks.
In a definition, the signature labels become parameters for the free
variables of the formula. A closed check starts with no names in scope.
Register every signature and store each elaborated formula body under its
signature name. Evaluate that body with the facts visible at each request.
Run the complete program above and account for the two answer sets and
the closed check. Return to the parentheses from section 2 and ask when
moving them changes what a formula says.

### 6. When can a binder move? — `Laws.lean`

Compare `(∃ org, Works(person, org)) ∧ Located("lab", "nz")` with
`∃ org, Works(person, org) ∧ Located("lab", "nz")`. The location test
has the same truth value for every choice of `org`. Prove the general
law in Lean. Moving the binder across the conjunction preserves truth
in every instance and under every assignment when its variable has no
free occurrence in the other conjunct. First prove that evaluating a
formula depends only on the values of its free variables. Then use that
result to carry the same witness in both directions of the equivalence.

Show why the condition matters by replacing the location test with
`Located(org, "nz")`. With Alice at the lab, the clinic in New Zealand,
and the outer `org` set to the clinic, the formula with the smaller
scope holds. After moving the binder, the two atoms require the same
workplace, and the formula fails. Run both evaluations on those facts.
The law is one step toward putting conjunctive queries into a form with
the existential binders up front, which connects to later rule bodies.
Close with the S3 question of whether a variable in both the person
position of `Works` and the country position of `Located` should pass
formation checks.

## Query contract

- Q1 keeps F0 declarations, ground assertions, and relation queries.
  In a formula atom, quoted strings are constants and identifiers are
  variables. The atom applies a previously declared base relation to
  one term per signature position. Only ground atoms can be asserted.
- All relation signatures share one namespace. The context stores each
  optional formula body under its signature name. A body's atoms resolve
  against the base relations declared at that point. Each request evaluates
  the body over the facts visible at
  that request.
- Conjunction `∧` groups to the right. A binder written `∃` takes one or
  more names and scopes over the
  formula after the comma. Multiple names abbreviate nested binders in
  written order, with the first name outermost. Parentheses can delimit
  a shorter scope. An inner binding takes precedence for occurrences of
  the same name.
- A definition's body uses its header names and locally bound names. Require
  distinct header names, each occurring free in the body. An empty
  header gives a Boolean query with zero output positions. A check
  evaluates a formula with no free variables.
- The active domain contains the constants that occur in the facts
  visible at the request. Variables range over that domain and literal
  terms denote themselves. A literal in a formula leaves the domain
  unchanged. An existential formula is false over an empty active
  domain. Report each satisfying output tuple once, in lexicographic
  order and with labels in header order. Each document starts with
  empty declarations and facts.

## Verification

The chapter examples agree with the hand calculations. Focused document
checks exercised grouping, nested scopes, repeated
variables, output order, empty results, zero-output definitions, independent
blocks, and diagnostics for scope, arity, and conflicting declarations.

The [evaluation module](../../LogicDsl/Logics/Relational/Q1/Evaluation.lean)
computes one answer for Alice with two witnesses and proves that enlarging
the facts preserves a successful closed check. The
[laws module](../../LogicDsl/Logics/Relational/Q1/Laws.lean) proves agreement
on free variables and truth preservation for the binder movement, and
evaluates the scope counterexample to `(true, false)`. Lean reported only
`propext`, `Classical.choice`, and `Quot.sound` as axioms for the checked
results.

The library build and repository hook pass. The generated Verso chapter
was previewed in Chromium with all six sections in order.
