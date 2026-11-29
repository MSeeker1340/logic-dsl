# Update Log

## 2026-11-29

- Updated the [Datalog implementation account](./datalog.md#scope-of-the-implementation)
  to describe saturation until stable and the finite program-universe
  termination argument.
- Added the formal `materialize_isLeastClosed` theorem to the [S4 D1
  evaluator](../../LogicDsl/Logics/Relational/D1/Evaluation.lean), proving
  closure and leastness under the implemented positive one-step semantics.
- Replaced range restriction with finite-domain universal assignment in the
  [Datalog account](./datalog.md), matching the S4 evaluator's rule-variable
  semantics.

## 2026-11-28

- Added an account of positive Datalog closure, finite fixed-point iteration,
  range restriction, and stratified negation alongside the [S4 implementation
  record](../project/s4-progress.md).
- Simplified the S4 negation example to show `Blocked` using an asserted fact
  only, and updated the [Datalog account](./datalog.md) for its new results.

## 2026-11-27

- Made the quantification over facts, domains, and assignments explicit in
  the [existential scope law](./conjunctive-queries.md#when-can-an-existential-binder-move).

- Removed the standalone monotonicity argument from [Conjunctive Queries](./conjunctive-queries.md).

## 2026-11-25

- Extended the [account of conjunctive queries](./conjunctive-queries.md#when-can-an-existential-binder-move)
  with a scope law and a counterexample involving a captured variable.

- Added the [account of conjunctive queries](./conjunctive-queries.md) with
  examples of shared variables, projected answers, and truth under fact insertion.

- Made explicit how the asserted atoms determine the interpretation of each
  relation name in [finite relational instances](./finite-relational-instances.md).

- Extended [finite relational instances](./finite-relational-instances.md) with
  the argument from single insertion to the truth of a check at its position
  in a sequence.

## 2026-11-24

- Added [finite relational instances](./finite-relational-instances.md),
  including the set-membership argument behind the effect of inserting a fact.

## 2026-11-05

- **Planning navigation**: Updated the theory index to point to coarse phase
  order and defer concrete proof goals to the active phase's mini-plan.

- **Full scope audit**: Reviewed all supporting articles. Removed the remaining
  implication that contextual checking must follow a simpler first language;
  declaration contexts are needed whenever a language requires them. Clarified
  that the theory index is supporting material, with sequencing supplied by the
  language roadmap.

- **Scope cleanup**: Made the typed-embedding explanation independent of the
  deferred ALC case study and removed its incoming overview-section link.

- **Embedding boundary**: Removed the typed-embedding article's commitment to
  concrete ALC syntax and splice sorts. The ALC stage will choose its own contract
  when active; the handoff scaffold and inherited decisions are deferred references.

## 2026-10-26

- **Navigation**: Updated the ALC example link to its section in the project overview.

- **References**: Removed transfer-document citations; retained the developed theory articles and links to language-design and Lean primary sources.

- **Design synthesis**: Digested the tutorial transfer into subject-level articles on embedded languages, typed embedding, static semantics, and scope/continuations. Corrected the review interpretation: the subject is DSL design; formal logics supply object languages.

- **Creation**: Added the DSL boundary article as a standalone design explanation, linked to the handoff and current module plan.
