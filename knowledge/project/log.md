# Update Log

## 2026-12-11

- Completed Chapter 8 and its first-reader review. The chapter follows blank-node witnesses, rule closure, projected matches, and validation failures through the checked graph examples. [Writing review](./s8-progress.md#chapter-8-writing-review)

- Completed the Chapter 7 writing pass and independent reader review. The chapter teaches ontology entailment through role restrictions, type elimination, and the unnamed-parent countermodel. [Writing review](./s7-progress.md#chapter-7-writing-review)

- Rewrote Chapter 6 from the checked implementation and restored tutorial rendering at its original address. [Writing review](./s6-progress.md#chapter-6-writing-review)

- Completed Chapter 5 and its independent reader review. The chapter traces list membership through term unification, clause selection, and bounded proof search. [Chapter review](./s5-progress.md#chapter-5-writing-review)

## 2026-12-10

- Completed the Chapter 4 writing pass and reader review. The D1 trace follows reachability to closure, and D2 introduces strata through the meaning of absence. [Writing review](./s4-progress.md#chapter-4-writing-review)

- Aligned Chapter 3 with the first two chapters’ tutorial rendering and documented the convention in the writing skill. [Q1S writing review](./s3-progress.md#december-writing-review)

- Completed the Chapter 3 writing pass and first-reader review. The chapter explains the need for positional sorts before tracing a shared variable, then uses checked requests to show how sorts restrict witnesses and outputs. [Q1S review](./s3-progress.md#december-writing-review)

- Set a 72-column limit for the Lean chapter sources after measuring the book in Chromium. The pre-commit hook checks staged file contents, and listings and results soft-wrap at narrower widths.

- Applied the official Lean tutorial's typography and theme to the book. [Theme source and licenses](../../Book/Theme/NOTICE.md)

- Rendered ordinary Lean comments and declaration docstrings with their declarations in the code listings. Module doc comments continue to provide the book narrative.

- Restored code-local implementation comments in the Lean source and configured the book renderer to omit ordinary comments from its listings.

- Moved standalone source comments into book prose or declaration documentation. The book now renders Lean's output below evaluation and DSL document examples across the chapters.

- Rendered Lean's `#eval` messages below the examples in Chapters 1 and 2, with the interactive messages also available from the blue underlines. [F0 review](./s1-progress.md#december-writing-review) · [Q1 review](./s2-progress.md#december-writing-review)

- Clarified the audience and the role of examples. Introductions state the logical concept and its role in the language. Worked examples show how the definition behaves. [Reader background](./overview.md#reader-background)

- Revised the opening chapters and completed first-reader review of all eleven sections, including the transition from ground facts to a shared witness. [F0 review](./s1-progress.md#december-writing-review) · [Q1 review](./s2-progress.md#december-writing-review)

## 2026-12-09

- Reworked the V1 employer example to select people through project
  assignments, with a matching SHACL subjects-of target in the
  [surface specification](./surface-language-specification.md#v1).

- Aligned the graph examples with explicit G2 schema syntax. The G1 example
  uses location, the G2 example distinguishes the quoted property
  `"subclass"` from the statement form, and V1 selects people using the
  ordinary property chosen for the example. [S8 phase record](./s8-progress.md)

- Adopted explicit G2 schema statements and class memberships. Ordinary triples
  use their quoted properties as edge names. Membership export takes the
  caller's chosen property. [G2 phase record](./s8-progress.md#g2--selected-schema-closure)

- Closed the S8 implementation pass and the S1–S8 implementation sequence.
  G1 records graphs, G2 checks schema consequences, Q2 preserves projected
  multiplicities, and V1 reports falsifying assignments.
  [Phase record and writing handoff](./s8-progress.md)

- Closed the S7 implementation pass at the maintainer-accepted revision
  `db8cd9b`. Rechecked both documents and recorded their reading order for
  the [writing handoff](./s7-progress.md#writing-handoff).

- Replaced Lean-term evidence in O1 and O2 documents with entailment
  checks over the DSL syntax. O1 eliminates impossible types, and O2
  assigns surviving types to named individuals. [S7 checks](./s7-progress.md#entailment-checks)

- Named the O1 countermodel in the semantics module and moved automatic
  inclusion proof search into the check module. The O1 document now
  supplies the countermodel by name. [S7 examples](./s7-progress.md#checked-examples)

- Restricted the O1 employment example to lab staff. The inclusion still
  shows how an existential witness transfers to a broader filler.
  [S7 examples](./s7-progress.md#checked-examples)

- Completed the S7 implementation pass for O1 and O2. Recorded the
  ontology surface forms, checked entailments, and countermodels for
  universal restriction and an unnamed parent. [S7 record](./s7-progress.md)

## 2026-12-03

- Anchored R1 in classical relational algebra in the overview and roadmap.
  Added selection and Cartesian product, demonstrated renaming in a
  worked join, and accounted for literal selection values in M1 scope.

- Extended the R1 database sidenote with SQL counterparts for union,
  difference, and positive closure, using the trail-and-shuttle graph.

- Added a sidenote in the R1 laws module connecting the employment example
  to relational database design and SQL. See the [S6 writing handoff](./s6-progress.md#writing-handoff).

- Proved in Lean that R1 positive closure computes exactly the positive paths
  and is the least fixed point of the reachability equation over binary input.
  See the [S6 record](./s6-progress.md#r1-laws).

- Added an R1 graph document using the full expression vocabulary and
  proved tuple-membership laws, composition over union, and edge
  preservation by closure. See the [S6 record](./s6-progress.md#r1-laws).

## 2026-12-02

- Switched positive transitive closure to postfix `Edge⁺` in R1 and M1.
  The [S6 record](./s6-progress.md#checked-models) describes the zero-step
  semantics for a future M1 `Edge*` operator.

- Aligned S6's literate source and phase record with the logic terminology.
  The [writing handoff](./s6-progress.md#writing-handoff) reserves database
  terminology for a later SQL sidenote.

## 2026-12-01

- Completed the S6 implementation pass. The [phase record](./s6-progress.md)
  explains R1 evaluation, M1 scope and tuple choices, the checked employment
  and reachability examples, and verification limits.

- Adopted direct main-session ownership of implementation and writing. The user selects the pass. Independent reader review is the sole delegated role. The pass instructions now live in repository skills.

## 2026-11-30

- Recorded that P1's current unification explanation needs a serious rewrite
  before the writing pass begins. The user is stopping the present review
  because P1 is a terminal lineage node; see [S5 writing readiness](./s5-progress.md#writing-readiness-and-review)
  and the [roadmap](./roadmap.md).

- Removed `partial` from P1's `elabTerm` and `unify`. Lean checks the former's
  structural measure by syntax-tree size and the latter's well-founded
  lexicographic measure over distinct pending variables and pending-equation
  size. A full project audit found no remaining `partial def`. Focused and full
  builds passed, and a differential regression matched the previous unifier
  on 57,122 generated inputs. See the [S5 record](./s5-progress.md#verification-and-limits)
  at revision `bffd58c`.

- Clarified that P1 clause paths are internal proof traces and are not part of
  the `#query` display. Corrected the numbering to count clauses only, in
  source order, and added a worked reading to the [S5 record](./s5-progress.md).

- Clarified P1 clause-variable scope: each used variable belongs in its local
  `∀` prefix, while unused prefix variables are allowed and vacuous. Updated
  the [surface contract](./surface-language-specification.md#p1) and
  [S5 record](./s5-progress.md).

- Recorded the P1 declaration syntax implementation at `fd2c9ae`. Focused
  direct and aggregate `lake env lean` checks covered syntax selection,
  annotations with varied identifier spelling, declaration-role and scope
  diagnostics, query outputs, residual-variable sharing, occurs-check
  rejection, body order, recursive freshness, proof paths, budget boundaries,
  missing and unknown annotations, cross-kind duplicates, and compatibility
  with F0/Q1S. `lake --quiet build LogicDsl.Logics.Relational.P1 Book`,
  `lake --quiet build`, and the commit hook's OKF validation and book
  generation passed.

- Adopted explicit P1 `: Predicate` and `: Constructor` annotations, following
  Q1S's typed declaration form. Focused checks, the full Lean build and the
  commit hook passed. See the [P1 contract](./surface-language-specification.md#p1)
  and [S5 record](./s5-progress.md) at revision `fd2c9ae`.

## 2026-11-29

- Completed the S5 P1 implementation pass. Added finite constructor terms,
  occurs-check unification, fresh clause variables, depth-first proof search,
  clause-path answers and a bounded named query. See the [phase record](./s5-progress.md)
  and [P1 surface contract](./surface-language-specification.md#p1).

## 2026-11-29

- Closed the S4 implementation pass while recording D2's formalization gaps:
  stratification correctness and least closure per stratum. Updated the
  [roadmap](./roadmap.md) and [S4 record](./s4-progress.md) to distinguish
  this follow-up from the completed implementation scope.
- Added Q1 formula checks and formula-defined relation actions to D1/D2,
  evaluated against each language's current closure. Updated the [S4 record](./s4-progress.md)
  and [surface contract](./surface-language-specification.md#d1-and-d2).
- Recorded the deferred concern about D1 proof complexity and the current
  suspects in the [S4 phase record](./s4-progress.md#deferred-review-d1-proof-complexity).
  Updated its evaluator summary to describe the full program-universe measure
  rather than the retired candidate-head fuel bound.
- Added the `materialize_isLeastClosed` theorem to D1/Evaluation.lean. It
  proves input inclusion, closure under one-step consequences, and leastness
  among closed supersets; see the [theory account](../theory/datalog.md#scope-of-the-implementation)
  and [S4 proof record](./s4-progress.md#verification-and-limits).
- Kept rule-evaluation semantics in the language modules. D2 imports D1's
  smaller matching and grounding operations, then composes them with its own
  negation and stratum closure. The [implementer guide](../../.agents/skills/logic-dsl-implementation/SKILL.md)
  records the global layout and the rule against forward-facing APIs.
- Removed D1/D2 range restriction. Rule variables now range over the finite
  domain of values in visible facts and rules; D2 shares that domain across
  strata. See the [S4 record](./s4-progress.md#finite-domain-rule-variables)
  and [surface contract](./surface-language-specification.md#d1-and-d2).

## 2026-11-28

- Completed the S4 implementation handoff for positive and stratified
  Datalog. The [phase record](./s4-progress.md) documents closure, safety and
  stratification at revision `47cecbb`; the [surface contract](./surface-language-specification.md#closed-sentence-checks)
  now limits D1/D2 `#check` to ground atoms.
- Simplified the [D2 example](../../LogicDsl/Logics/Relational/D2/Document.lean)
  to use only the asserted blockage. The phase record and
  [Datalog theory](../theory/datalog.md) now give its five-answer and
  two-answer results at revision `93e39fe`.
- Extracted Q1's shared `q1Atom` and binder-free `q1Conjunction` syntax and
  elaborators for use in D1/D2. The [S2 record](./s2-progress.md) and
  [S4 record](./s4-progress.md) describe the reuse at revision `23d99bb`.
- Removed the duplicate conjunction elaboration walk. Q1 now elaborates the
  shared syntax to one `Formula` tree, and D1 lowers that tree to ordered
  premises; see the [S4 record](./s4-progress.md) at revision `9f94ee1`.
- Replaced the injected conjunction category with flat D1/D2 premise lists.
  Q1 keeps its own recursive formula grammar, and both rule languages reuse
  `q1Atom` and `elabAtom`; see the [surface contract](./surface-language-specification.md#d1-and-d2)
  and [S4 record](./s4-progress.md) at revision `789202b`.

## 2026-11-28

- Standardized elaborator naming: declaration state is `Context`, and parsed constructs are translated through `elabX` functions, following F0's `elabDeclaration` and `elabAtom`. Applied the convention to Q1S and recorded it in the [implementer guide](../../.agents/skills/logic-dsl-implementation/SKILL.md).

- Renamed Q1S's `elabBindings` to `resolveBindings`: it operates on extracted values rather than consuming a syntax node. Clarified the distinction in the [implementer guide](../../.agents/skills/logic-dsl-implementation/SKILL.md).

- Completed the [S3 Q1S implementation record](./s3-progress.md). Sorts annotate base relation arguments; definitions and existential binders infer sorts from use or accept annotations, and evaluation uses sort-specific fact active domains.

- Closed the S3 implementation pass with an account of sort constraints during elaboration and how Q1S's simple inference relates to typed DSL design. The [phase record](./s3-progress.md) distinguishes this syntax-directed equality checking from general unification.

- Moved the [writer’s guide](../../.agents/skills/logic-dsl-writing/SKILL.md) into the project scope and made the orchestrator arbitrate every writing turn.

- Closed the [S2 chapter record](./s2-progress.md) against the six published modules. Rechecked the staffing document and the binder-movement counterexample.

- Replaced the standalone reviewer launcher with a native read-only reviewer that can follow references from the passage.

- Introduced the two-pass workflow and moved Lean conventions and book wiring to the [implementer’s guide](../../.agents/skills/logic-dsl-implementation/SKILL.md). S1 and S2 are complete.

## 2026-11-27

- Made free-variable agreement a private lemma supporting the
  [Q1 scope law](./s2-progress.md#6-when-can-a-binder-move--lawslean).

- Introduced `Formula.Equivalent` before the [Q1 scope law](./s2-progress.md#6-when-can-a-binder-move--lawslean)
  and used it in the statement of `Formula.move_exists`.

- Allowed unused Q1 definition parameters. Their output positions range
  over the active domain whenever the body holds. [Q1 query contract](./s2-progress.md#query-contract)

- Framed [section 2.5](./s2-progress.md#5-defining-and-querying-relations--documentlean)
  around naming formulas and querying the resulting relations.

- Removed the monotonicity proofs from [Q1 evaluation](./s2-progress.md#4-finding-witnesses-and-answers--evaluationlean).
  The chapter moves from computing projected answers to evaluating requests
  with the facts visible at their positions.

- Simplified [S2 evaluation](./s2-progress.md#4-finding-witnesses-and-answers--evaluationlean)
  to teach how assignments supply variable values. Deferred constant
  substitution and its evaluation theorem until a chapter needs to
  rewrite formulas.

- Moved the syntax-size lemma to the Utilities appendix, so the Q1
  [elaboration walkthrough](./s2-progress.md#3-elaborating-terms-and-formulas--elaborationlean)
  can state the measure and link to the proof.

- Matched F0's elaborator interface in Q1 with a formula context holding
  relation signatures and variable scope. The [chapter plan](./s2-progress.md#3-elaborating-terms-and-formulas--elaborationlean)
  places the recursive walkthrough and termination argument after the
  formula elaborator.

- Resolved gaps in first introductions across F0 and Q1. Q1 now develops
  formula scope and evaluation with explicit inputs before introducing
  relation definitions at the document boundary. [Q1 chapter plan](./s2-progress.md)

## 2026-11-26

- Aligned the [Q1 grammar examples](./s2-progress.md#2-writing-terms-and-formulas--grammarlean)
  with F0 by checking which strings the grammar accepts.

- Simplified Q1's grammar to use `∧` and `∃` directly and updated the
  [logical notation convention](./surface-language-specification.md#logical-notation).

- Followed free occurrences with constant substitution in [Q1 abstract syntax](../../LogicDsl/Logics/Relational/Q1/AbstractSyntax.lean)
  and proved its agreement with assignment extension in [Q1 evaluation](../../LogicDsl/Logics/Relational/Q1/Evaluation.lean).

- Reused F0 signatures for Q1 relation definitions and stored formula bodies
  by signature name. [Q1 query contract](./s2-progress.md#query-contract)

- Added Verso HTML generation to the [pre-commit hook](../../.githooks/pre-commit)
  and updated the [tutorial workflow](../../.agents/skills/logic-dsl-implementation/SKILL.md#preparing-a-teaching-module).

- Checked the [chapter transitions](./s2-progress.md) against the tutorial guide.
  Revised the introductions to terms, free occurrences, grouping, and the
  active domain. Tightened the document prediction and scope counterexample.

- Revised the transitions in all six [conjunctive query sections](./s2-progress.md).
  The introduction now describes F0's ground-atom check in terms of assertion.
  Each section connects the preceding result to the next language question.

- Opened [section 2.1](../../LogicDsl/Logics/Relational/Q1/AbstractSyntax.lean)
  with the need to express conditions across facts before illustrating
  conjunction and existential quantification with the staffing query.

- Rewrote [section 2.1](../../LogicDsl/Logics/Relational/Q1/AbstractSyntax.lean)
  to carry the lab question from Chapter 1 through the New Zealand staffing
  example, tracing Alice and Ben before building the formula and view.

- Shortened the [Q1 introduction](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean)
  to the motivation for formulas and the staffing condition that illustrates it.

- Used the same staffing facts to compare one shared witness with two
  independent witnesses in [Q1 section 2.1](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean).

- Began [Q1 section 2.1](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean)
  with the general problem of specifying a condition on an output tuple.
  The staffing query illustrates the representation after that argument.

- Started [Q1 section 2.1](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean)
  with the staffing query. Its location atom introduces terms, and the
  shared workplace leads to conjunction and binding.

- Stated the design motivations directly in
  [Q1 section 2.1](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean).
  Terms distinguish fixed values from values to find, formulas connect
  matches across relations, and the view header fixes output order.

- Updated the [reader background](./overview.md#reader-background) to
  assume informal reasoning with logical connectives and quantifiers,
  ordinary Lean, and basic tactics. The chapters develop formal notation,
  semantics, and metaprogramming as they use them.

- Consolidated the conjunction and quantifier walkthrough in
  [Q1 section 2.1](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean).
  Its introduction and headings describe how the constructs are represented.

- Put the complete formula type before the constructor walkthrough in
  [Q1 section 2.1](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean).
  The reader builds the conjunction in its own subsection and wraps it
  with a binder in the next. The examples focus on shared assignments
  and binding scope.

- Used object names directly for Q1 evaluation and answers. Literals and
  variable assignments both supply names for ground-atom lookup.

- Stored object names directly in [F0 ground atoms](./s1-progress.md).
  Fact storage and query reporting use the resulting tuples of names.

- Gave both kinds of [Q1 term](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean)
  a direct name. Evaluation turns literal names into F0 constants when it
  constructs a ground atom for lookup.

- Revised [Q1 section 2.1](./s2-progress.md#1-from-ground-atoms-to-formulas--abstractsyntaxlean)
  so readers build a one-atom example and trace a conjunction before
  using a binder to keep the workplace local.

- Moved Q1 formation and evaluation rules into the
  [Q1 contract](./s2-progress.md#query-contract). The global surface
  spec records shared conventions and cross-language examples. Moved
  fragment-specific open questions to the
  [roadmap](./roadmap.md#open-questions-for-later-chapters).

- Renamed the shared modules and the appendix to Utilities. Introduced each
  utility by its behavior and made its definition optional reading.
  [Teaching module guidance](../../.agents/skills/logic-dsl-implementation/SKILL.md#preparing-a-teaching-module)

- Included the frontend utility modules in a linked appendix in the
  [Verso book](../../Book.lean). Introduced answer formatting before its
  first use in F0 and connected the Q1 call to that earlier explanation.
  [Teaching module guidance](../../.agents/skills/logic-dsl-implementation/SKILL.md#preparing-a-teaching-module)

## 2026-11-25

- Completed the approved [Q1 chapter](./s2-progress.md). The view produces
  Alice before Bob's assertion and both people afterward. The chapter
  proves monotonicity of a closed check and the scope condition for moving a
  binder. The [verification record](./s2-progress.md#verification) covers the
  document checks, proof assumptions, build, and book preview.

- Specified [Q1 formation and evaluation](./s2-progress.md#query-contract)
  and shared identifier reading, arity checking, and answer formatting
  between the two implementations.

- Added a [sixth S2 section](./s2-progress.md#6-when-can-a-binder-move--lawslean)
  on moving an existential binder across a conjunction. The plan includes
  a proof of the scope condition and a counterexample when it fails.

- Expanded the [S2 outline](./s2-progress.md#published-chapter) into
  five book sections with Lean file names, worked checkpoints, and the
  complete program that the reader will build.

- Proposed the [S2 reading order and query contract](./s2-progress.md) for
  the chapter outline review.

- Restored the S1 phase identifier in the roadmap table.

- Trimmed `AGENTS.md` to standing repository rules. The roadmap owns chapter
  planning and review, and the chapter guide records its import baseline.

- Reviewed the project, theory, and reference scopes for stale decisions,
  misplaced guidance, and incoming links. Kept chapter status and
  implementation detail in the [chapter guide](./s1-progress.md) and this
  log. Removed the standalone ALC handoff page. The archived scaffolds and
  design notes remain in `reference/alc-handoff` at
  `f268fdb78a9a40b7814e25f21f7cd6ee526e99fb`.

- Used the chapter title and plain-language descriptions for the first
  chapter in project-wide navigation. Kept the walkthrough in the
  [chapter guide](./s1-progress.md) and limited the overview's
  implementation section to project-wide guidance.

- Recorded [how to prepare the teaching modules for the book](../../.agents/skills/logic-dsl-implementation/SKILL.md#preparing-a-teaching-module)
  after review of the live F0 chapter. Deferred further styling changes.

- Built the [F0 HTML tutorial](../../.agents/skills/logic-dsl-implementation/SKILL.md#preparing-a-teaching-module) with the Manual
  genre from the Basic Book template. The chapter includes the five Lean
  modules in reading order. The earlier literate site used a module index
  and rendered some code tokens in black against a dark background under
  the browser's dark preference. The Manual genre's Markdown importer
  dropped soft line breaks, so the modules use native Verso comments for prose.

- Recorded final approval of all five steps in the [S1 progress record](./s1-progress.md).
  The chapter passed OKF validation and the Lean build. Its final document
  returned both membership results and the two labeled employment assignments.

- Removed the opening membership exercise and duplicate program sketch from
  the [document section](../../LogicDsl/Logics/Relational/F0/Document.lean).
  The executable employment example follows the document elaborator.

- Completed the [S1 reading-flow review](./s1-progress.md). The arity
  examples precede context lookup, and the fact-set example makes its
  declaration assumptions explicit. The final section opens with the
  Lean calculation and closes with two workplaces so readers can see
  which part of a more selective query they still perform themselves.

- Closed the [S1 tutorial](./s1-progress.md) with the executable F0 program
  and the question of finding a value for an open position. Removed the
  prefix proof and its supporting insertion lemma. Future tutorial proofs
  are selected for the question they answer about the logic.

- Moved the distinct-label check into declaration elaboration. A duplicate
  points to the repeated identifier before the signature enters the context.

- Specified the shared [assignment display](./surface-language-specification.md#query-answer-notation)
  and applied it to F0 relation queries, including empty results and zero-arity
  facts. Querying a signature with repeated labels gives a diagnostic.

- Connected the [document elaborator](../../LogicDsl/Logics/Relational/F0/Document.lean)
  to the earlier `elabX` pattern and explained its `CoreM Unit` result in terms
  of block-local declarations and source-associated request output.

- Gave relation declarations their own [syntax category](../../LogicDsl/Logics/Relational/F0/Grammar.lean).
  The document runner passes the declaration node to its elaborator, which
  owns the pattern for the relation name and labels.

- Reframed the [document tutorial](../../LogicDsl/Logics/Relational/F0/Document.lean)
  around expressing a complete F0 program. Relation queries now report labeled
  tuples with Lean's standard list and pair representation.

- Restored derived `Repr` for the three F0 AST structures and removed the
  printer lesson. The [implementer’s guide](../../.agents/skills/logic-dsl-implementation/SKILL.md#executable-examples-and-proofs) records
  the bottom-up AST convention and the preference for structures for
  single-constructor nodes, including parameterized ones.

- Updated F0's AST display to show the type name and labeled fields on
  each node. A single-constructor inductive example on the pinned toolchain
  confirmed that derived printing shows constructor names and positional
  arguments. The tutorial keeps structure projections for its arity checks
  and uses custom display instances. [AST examples](../../LogicDsl/Logics/Relational/F0/AbstractSyntax.lean)

- Changed the [AST display](../../LogicDsl/Logics/Relational/F0/AbstractSyntax.lean)
  to use the existing Lean constructors and list notation. The displayed
  employment atom elaborates back to the hand-built value.

- Updated the [AST examples](../../LogicDsl/Logics/Relational/F0/AbstractSyntax.lean)
  to print signatures, constants, and ground atoms as S-expressions. Lean
  displays the same tree for the hand-built and elaborated employment atom.

- Revised the F0 tutorial to derive each relation's set of tuples from the
  asserted ground atoms. Renamed the semantics module and updated the
  [reading order](./s1-progress.md). AST and elaboration examples display
  Lean's derived representation. Labeled formatting belongs to the document
  query that uses it. Empty relation queries display `∅`.

- Added a worked table beside the [row lookup](../../LogicDsl/Logics/Relational/F0/Facts.lean).
  The Lean example selects two employment tuples from three facts and displays
  their values in the declared column order.

- Consolidated the request discussion with the document grammar and runner.
  Row lookup now sits with the other database semantics. [S1 reading order](./s1-progress.md)

- Reordered [step 5](./s1-progress.md) around the questions an author can
  ask about recorded facts. The reader now runs the employment document
  before generalizing its two check results with the insertion law.

- Simplified [step 5](./s1-progress.md) during review. The document runner
  handles bare atoms directly and answers each request with its own result
  type. Removed the mixed operation type and its internal `record` tag.
  The membership proof now inducts on the atoms from assertion lines.

- Brought the [S1 document](./s1-progress.md) to the chapter review.
  Lean checked the prefix theorem using the insertion law and ran the
  employment document through the public import. Additional document checks
  covered duplicate facts, relation isolation, ordered output fields, an empty
  result, a zero-position tuple, and independent blocks. Invalid inputs
  reported unknown names, duplicate declarations, wrong arities, and a
  missing final semicolon. The README now opens with the runnable language.

- Approved step 4. Step 5 will use the insertion law in the proof that a
  successful ground check finds an earlier assertion in the document.

- Simplified the F0 tutorial to use `Context` and `Database` as type
  abbreviations. The examples and insertion proof now use the map and set
  operations directly. `Context.declare` still checks that a name is fresh.

- Compared list storage with the pinned toolchain's hash collections.
  The [context](../../LogicDsl/Logics/Relational/F0/AbstractSyntax.lean)
  now looks up signatures by name in a hash map. The
  [database](../../LogicDsl/Logics/Relational/F0/Facts.lean) stores atoms
  in a hash set. Lean checked the insertion theorem and examples covering
  duplicate declarations, repeated facts, reversed arguments, and the same
  tuple in distinct relations.

- Added a [closing comparison of the two F0 elaborators](../../LogicDsl/Logics/Relational/F0/Elaboration.lean).
  It relates their shared inputs and quotation patterns to the different
  results a document elaborator needs from a declaration and an atom.

- Introduced `CoreM` at its first use in the [grammar](../../LogicDsl/Logics/Relational/F0/Grammar.lean)
  and connected it to source diagnostics in the [elaborator](../../LogicDsl/Logics/Relational/F0/Elaboration.lean).
  Simplified two `map` calls and clarified the [readability guidance](../../.agents/skills/logic-dsl-implementation/SKILL.md#executable-examples-and-proofs).

## 2026-11-24

- Reframed the [elaboration opening](../../LogicDsl/Logics/Relational/F0/Elaboration.lean)
  around constructing the same F0 AST from parsed syntax that the reader
  previously built by hand. The arity example now follows that translation.

- Shortened the opening of the [F0 elaboration tutorial](../../LogicDsl/Logics/Relational/F0/Elaboration.lean)
  and placed the explanations of quotation patterns, string literals, and
  source diagnostics beside their uses in the implementation.

- Moved the explicit declaration context and its lookup example next to the
  [AST arity check](../../LogicDsl/Logics/Relational/F0/AbstractSyntax.lean).
  The grammar's final one-argument example now leads directly into
  [elaboration](../../LogicDsl/Logics/Relational/F0/Elaboration.lean).

- Built step 4 of the [F0 tutorial](../../LogicDsl/Logics/Relational/F0.lean).
  The elaborator recovers the declaration and the ordered constants from
  written syntax and reports name and arity errors at their source. The
  database examples checked absence, presence, repeated insertion, and
  reversed arguments. Lean proved the insertion law for arbitrary ground
  atoms and databases. Step 4 is awaiting review.

- Approved the [F0 surface grammar](../../LogicDsl/Logics/Relational/F0/Grammar.lean)
  and selected the elaboration and database semantics in [step 4](./s1-progress.md).

- Expanded the [item grammar discussion](../../LogicDsl/Logics/Relational/F0/Grammar.lean)
  with a reading of Lean's `ident,*` shorthand and the result of parsing a
  declaration with a trailing comma.

- Revised the [grammar tutorial](../../LogicDsl/Logics/Relational/F0/Grammar.lean)
  to open with the intended document and explain Lean's category names.
  Assigned the semicolon to the enclosing block in the [surface specification](./surface-language-specification.md#shared-surface-core).

- Added [step 3 of the F0 tutorial](../../LogicDsl/Logics/Relational/F0/Grammar.lean).
  Five parser evaluations demonstrated the declaration and fact forms,
  missing punctuation, unquoted arguments, and a grammatical one-argument
  employment atom. The [fragment entry point](../../LogicDsl/Logics/Relational/F0.lean)
  links the parser-independent abstract syntax and grammar in reading order.
  Step 3 is awaiting review.

- Approved the [F0 abstract syntax and employment example](../../LogicDsl/Logics/Relational/F0.lean)
  and selected step 3 of the [S1 plan](./s1-progress.md).

- Used the reversed employment atom to motivate [argument sorts](./overview.md#many-sorted-facts-and-queries).
  The [F0 tutorial](../../LogicDsl/Logics/Relational/F0.lean) displays the pretty-printed
  atom and the reversed atom's signature check with `#eval` and expected-output comments.

- Moved the choice between inferred arities and declared signatures before
  the first Lean structure in [F0](../../LogicDsl/Logics/Relational/F0.lean).
  Recorded how the agreed lineage guides feature selection and how the reader
  participates in each design choice in the [writing guide](../../.agents/skills/logic-dsl-writing/SKILL.md#planning-the-reading-order).

- Revised the [F0 signature examples](../../LogicDsl/Logics/Relational/F0.lean)
  to explain the option of inferring arity, check a missing argument against
  the declaration, and pretty-print an atom using its position labels. Added
  guidance on naming arguments and intermediate values in tutorial examples
  to the [implementer’s guide](../../.agents/skills/logic-dsl-implementation/SKILL.md#executable-examples-and-proofs).

- Added the abstract syntax section to the [F0 tutorial](../../LogicDsl/Logics/Relational/F0.lean).
  Lean checked the signature and ground atom for the employment example,
  their label–argument pairing, and the claim that exchanging the constants
  gives a different atom. Step 2 is awaiting review.

- Approved the [step 1 opening](../../LogicDsl/Logics/Relational/F0.lean)
  and selected step 2 of the [S1 plan](./s1-progress.md).

- Revised the [F0 opening](../../LogicDsl/Logics/Relational/F0.lean) during
  step 1 review to give the mathematical meaning of a relation and explain how
  recorded facts determine its tuples in F0.

- Began S1 with the [F0 tutorial opening](../../LogicDsl/Logics/Relational/F0.lean).
  The [S1 progress record](./s1-progress.md) preserves the approved outline,
  including the reason for adding surface notation to a language already
  expressible through its AST. Step 1 is awaiting review.

- Made the [phase order](./roadmap.md#phases) the tutorial’s reading and
  writing order. Each chapter draws on what the reader has already built.
  F0 is S1, Q1 is S2, and Q1S is S3. Datalog follows in S4, and the
  subsequent phases retain their relative order through S8. Q1S and D1
  both extend Q1 in the [language lineage](./overview.md#language-lineage).

- Revised the [phase table](./roadmap.md#phases) so F0 and
  Q1 each have a teaching module and a separate reading-order review. F0
  starts from Lean alone and ends with an executable facts language. Q1
  imports it to build queries.

- Made first introductions part of [overview review](./roadmap.md#working-within-a-phase).
  A reader brings ordinary Lean and basic tactics. Both the modeling ideas
  and the techniques for extending Lean need to be taught from their first use.

## 2026-11-20

- **Q1S in the roadmap.** Included the sorted query extension alongside its
  Q1 prerequisite in the phase table and kept its scheduling independent of D1.
- **Roadmap and surface DSL.** Linked each phase to its specified surface
  forms and the logical result its example should explain. The S1 boundary
  exercises a named view at two document positions and a closed-formula
  check. The phase workflow distinguishes settled notation from the design
  choices that depend on the selected increment.
- **Overview exposition.** Connected the DSLs introduced in the project
  purpose to their use in logic-based modeling and the rationale for the
  lineage. Restored the revisions to the development and implementation
  sections.
- **Project orientation.** Restored the account of logic-based modeling and
  the rationale for a branching development in the [overview](./overview.md).
  The opening locates the specification and roadmap and distinguishes the
  current scaffold from the planned teaching fragments.
- **Lineage first.** Placed the [language lineage](./overview.md#language-lineage)
  and its diagram directly after the project purpose. Shared notation and
  semantic contracts now sit beneath the lineage they describe.
- **Surface specification and overview hierarchy.** Introduced the
  [surface specification](./surface-language-specification.md) at the start
  of the [overview](./overview.md). Grouped the shared notation, lineage, and
  semantic contracts under language design. Grouped source organization and
  verification under the Lean implementation.
- **Overview structure.** Integrated Q1S into the account of the lineage.
  Consolidated the material on examples, proofs, and Lean sidenotes into a
  single account of developing a fragment. Preserved the link targets for
  sorted queries and result metadata.
- **Project framing and surface specification.** Clarified the educational
  purpose of developing the DSLs in the [overview](./overview.md). Aligned
  the Q1 sidenote and the [S1 phase boundary](./roadmap.md#phases) with
  named views and sequential requests. Replaced design-review commentary
  with current implementation status.
- **S1 history.** Removed the old implementation and syntax from the overview,
  surface-language specification, and active guidance. The November 6 entry
  records the historical implementation and its provenance.
- **Surface-language specification.** Renamed the existing document to the
  [Logic DSL Surface Language Specification](./surface-language-specification.md)
  and introduced it in the overview as the informal specification for the lineage.
- **Surface design location.** Consolidated the shared syntax, identifier and
  notation conventions, request forms, and grammar questions in the
  [surface-language document](./surface-language-specification.md). The overview links to
  that document alongside its account of the lineage and semantic contracts.
- **DSL identifiers.** Recorded ASCII English names, `snake_case` for atomic
  names, and `UpperCamelCase` for predicates and types. Also applied
  `snake_case` to variable and argument labels. Aligned the examples and linked
  the convention from the repository guidance.
- **Logical spellings.** Standardized the DSL examples on Unicode and recorded
  English aliases for the same first-order constructs. Assigned the first
  alias macro example to Q1, where conjunction enters the lineage.
- **Surface review complete.** Recorded the shared core of explicit `def`
  declarations, bare sentences, lexical binders, and named requests. Aligned
  the P1 constructor and O2 individual declarations in the examples. Kept
  detailed grammar and reasoning choices in their implementation phases.
  Checked all nine comparison tables and the preserved reference commit.
  The repository hook passed OKF validation and the Lean scaffold build.
- **V1 implication.** Described `→` as ordinary logical implication.
  `#validate` reports assignments that falsify the named predicate.
- **Named validation candidate.** Moved the focus binder and guarded condition
  into a `def`. The `#validate` request takes that name and reports targets
  failing the condition.
- **Q2 variable and projection candidate.** Reused plain variables with
  binders in a `def` header. A second definition projects the matched rows
  with R1's projection notation and retains their multiplicities.
- **Bare-name blank-node declaration.** Used `def workplace;` in the G1
  candidate. Parentheses mark a predicate signature, so the blank declaration
  can use the bare name.
- **Bodyless blank-node declaration.** Changed the candidate spelling from
  `def workplace := blank;` to `def blank workplace;`. The item declares a fresh
  graph-local node with a handle.
- **Blank-node declaration candidate.** Reworked the graph comparison to
  declare a blank node with `def` and reference it from separate triples.
  The graph retains node identity and existential interpretation. Sequential
  requests can observe each triple after it is added.

## 2026-11-19

- **Graph witness candidate.** Used an explicit existential binder over a
  conjunction of triples in the G1 comparison. Its scope is one document
  item. The Turtle counterpart uses a repeated graph-local blank-node label.
- **Graph surface candidate.** Replaced the built-in `Triple` spelling in the
  examples with a declared ternary relation. Named graph terms use quoted
  strings, and a separate schematic form marks a blank node. Updated the O2
  examples to quote individual names as well. G2's vocabulary assignment
  remains a design question.
- **Query result metadata.** Recorded that elaboration preserves the ordered
  argument labels so `#query` can report name-to-value assignments. The S1
  reference already carries labels on relation signatures and uses indices for
  query projections. Named view results in the planned interface also need
  their output labels. Linked this requirement from the S1 boundary.
- **Closed-sentence check candidate.** Used `#check` in the Q1, ontology, and
  graph entailment examples. Recorded the possible shared request and its
  fragment-specific reasoning contracts, including bounded counterexample
  search in M1 and inconclusive search in P1.
- **Shared query keyword.** Adopted `#query model for 3;` for the M1 model-finding
  example alongside the name-only form for relation answers. Recorded the
  command in the overview, roadmap, and Alloy comparison. M1's scope semantics
  belong to its design round.
- **Named query candidate.** Revised the comparison tables to have `#query`
  take a name. Q1 puts the output binders and formula in a view definition.
  Updated Datalog, Horn, and graph query examples to use a named request.
  An inline form remains a possible shorthand with a request-local definition.
  Checked the SQL view's results in SQLite before and after adding a fact.
- **Sentence item candidate.** Updated the surface examples to use bare
  sentences for context additions. Facts, rules, model constraints, and
  ontology inclusions use this form. Soufflé's separate relation declarations
  and rule items motivated the comparison. The spelling remains under review.
- **Shared declaration keyword.** Adopted `def` for signatures and for
  signature-plus-body definitions where the fragment admits a body. Recorded
  completion of an earlier signature as an open question. Moved the working
  side-by-side examples into their own concept and synchronized the overview,
  index, and roadmap with it.
- **Verification.** Checked all nine comparison tables and their project links.
  Executed the two SQL queries in SQLite and checked the expected rows. The
  repository hook passed OKF validation and the Lean scaffold build.

## 2026-11-18

- **Graph name scope.** Adopted simple symbolic names for the graph lineage.
  RDF IRIs and prefix processing stay in source-language examples. Clarified
  that each family supplies the grammar for its own formulas and expressions.
- **Sequential document.** Adopted a single document grammar with declarations
  and read-only requests in source order. For F0/Q1, relation signatures precede
  use and each request observes the database at its position. This supersedes the
  separate value forms and whole-block signature visibility of the S1 reference
  for the planned authoring interface. The standalone REPL remains an interface
  option, and custom Lean `do` elements remain a mechanism for a later construct
  that needs to control host elaboration of the remaining statements.
- **Q1S lineage scope.** Selected Q1S as the many-sorted facts-and-queries branch
  of Q1 and the sole increment dedicated to general object-language sorting.
  Retained the direct Q1-to-D1 path and made Q1S independent of S2 scheduling.
  Replaced the suspended lineage decision with this scope. Q1S's detailed sort
  rules and syntax belong to its design round.
- **Verification.** The repository hook passed OKF validation and the seven-job
  Lean scaffold build. Checked the Q1S links and both outgoing diagram edges
  from Q1 for the rule and sorting increments.

## 2026-11-06

- **S1 preservation and review boundary**: At the user's request, committed all
  current S1 source, proofs, tests, examples, build configuration, README, guidance,
  and contemporaneous knowledge on local branch `reference/s1-current-syntax`,
  commit `1ea0211351586f6d669b35edf112607494945123`, based on main's
  `e2cd40a` baseline. The snapshot preserves the implemented `db` and
  `query { select …; where … }` syntax, including `?` variables. Its OKF/Lean hook
  passed with the 35-job build before preservation. Returned to `main` without
  merging implementation changes. Main's source, configuration, README, and
  AGENTS.md remain at the baseline; only knowledge changes are carried forward.
- **Naming and basic syntax decisions**: Retained the agreed use of descriptive
  module/namespace names rather than local F0/Q1 tracking labels, braces and
  semicolon statement syntax, removal of the unexplained `!` suffix, and named
  relation-position declarations. Signature/fact AST distinctions do not require
  separate surface containers. The earlier combined `db` name replaced `facts`
  because the container also held declarations; the newer common `dsl` document
  is the current candidate for review, rather than an implemented replacement.
- **Query and pedagogical direction**: Retained ordered output variables in a
  header, explicit existential quantification of hidden variables, and progressive
  surface compatibility across the lineage. The calculus-style output/formula
  separation distinguishes a narrow query from a facility that also accepts
  contextual definitions. Both explicit conjunction and a specified implicitly
  conjunctive formula block can be pedagogical. Earlier arrow and query-block
  proposals were alternatives examined in discussion, not selected standards.
  Textbook/language evidence is retained without claims of comparative teaching
  effectiveness. Syntax assessment concerns grammar, scope, and binding rather
  than algorithms or concrete query semantics, and must not infer user preferences.
- **Shared document and requests**: Recorded the user's `dsl` and `#`-command
  proposals as the current architecture for independent review. Context-building
  declarations are distinct from requests preserving the surrounding context;
  formulas have their own grammar and conceptual AST layer. A query specification
  adds an output binder to a formula, while proposed `#check` consumes a closed
  formula. Temporary command contexts, if added, stay outside the formula grammar
  and do not leak into later statements. Exact embedding and visibility remain
  unresolved. Lean's prefix convention and message reporting support the analogy
  without enforcing the DSL's proposed preservation contract.
- **Brace-free query candidate**: Following the user's latest question, recorded
  `#query (outputVariables) formula;`, parallel to `#check formula;`, without a
  required brace pair after `#query`. A tuple/formula separator remains optional
  for readability. Formula grouping and the scope of any implicit-conjunction
  block are independent questions. No parser or AST migration was authorized.
- **Many-sortedness suspension**: Retained the user's decision to postpone
  many-sorted/typed-language selection. Restored the question to the overview's
  lineage context for the requested independent review. No phase, sort syntax,
  or discipline is selected; relation-position labels alone are not sorts.
- **Review handoff**: Consolidated decisions, current candidate, schematic
  examples, open questions, branch provenance, and the implementation hold in the
  overview. Synchronized the coarse roadmap and reference navigation. The user
  will launch the independent reviewer; no reviewer agent was launched here.
- **Verification**: On main, the OKF/Lean pre-commit hook passed with the restored
  7-job scaffold build. Whitespace checks and 78 local Markdown links/anchors
  across 23 files passed. Confirmed that changes from the original main baseline
  are confined to knowledge/, and that the S1 reference commit retains its source
  and parser files. These checks do not execute the proposed syntax.

## 2026-11-05

- **Readiness review**: Reviewed the complete pending repository baseline before
  starting language phases: source scaffold, toolchain/dependencies, CI and local
  hook, active guidance, conceptual overview, phase roadmap, and reference archive.
  Found no blocking issues. Clean rebuild and executable smoke check passed;
  the OKF/Lean hook, shell syntax, and whitespace checks passed. Checked 61 local
  links and anchors across 22 Markdown files and scanned 17 active documents for
  obsolete scope/task markers. Confirmed only the two neutral Lean entry files
  are active and the ALC archive commit is unchanged. CI action references and
  the build override were checked against their official definitions; hosted CI
  was not run locally. No implementation phase was activated.

- **Phase-sized planning**: Replaced the detailed combined roadmap/backlog with
  six coarse phases, each containing small plan–code stages and a handoff boundary.
  Removed speculative task IDs, exhaustive future acceptance gates, dependency
  bookkeeping, and duplicated language contracts. These removals are planning
  changes, not completion evidence. Retained brief language/Lean pairings in the
  overview; concrete designs, proof goals, and checks are chosen during the active
  phase's iterative mini-plan. Work stops at the phase boundary before expanding
  or implementing another phase.

- **Full scope audit**: Reviewed active guidance, overview, roadmap, README,
  theory, and references as one bundle. Removed archive-specific overview/status
  text, the withdrawn DS-01 discussion, preservation bookkeeping from the active
  plan, and remaining archived-API comparisons in O1/O2 tasks. The current route
  explicitly begins with F0/Q1; description logics remains S5. Archive details
  were recorded in the historical logs and reference branch.

- **Architecture wording**: Removed residual archive-specific framing from source
  organization; the description now states the active design principles directly.

- **Overview cleanup**: Removed the residual standalone ALC case-study section.
  ALC remains a planned lineage node with its design task in the roadmap; the
  overview retains only the deferred archive record outside the shared lineage
  and semantic comparisons. Updated incoming links and explanations.

- **ALC archive**: Created local branch `reference/alc-handoff` at
  `f268fdb78a9a40b7814e25f21f7cd6ee526e99fb`, preserving all nine available Lean
  scaffolds byte-for-byte, the former library imports, and inherited design notes.
  Used an isolated Git index to leave `master`, its HEAD/index, and unrelated
  uncommitted work intact. Original transfer inputs could not be found in the
  available checkout or committed history; the branch preserves surviving
  scaffolds and does not claim to restore those inputs.
- **Fresh design**: Removed the archived ALC modules and their shared-interface
  and antiquotation placeholders from the active source tree. Replaced the
  library imports with a neutral root and synchronized the scaffold README.
  Withdrew DS-01 as an active design prerequisite, added ARC-01 as preservation
  evidence and O1-DESIGN as a future task, and removed requirements to retain the
  archived entry points, constructors, frontend split, or shared interfaces.
  O1/O2 first establishes a design from the new lineage, then consults the archive
  for selective reuse; earlier stages have no archive dependency.
- **Archive verification**: Exported the reference branch into a separate
  temporary checkout and built both ALC entry modules successfully (10 jobs).
  This checks the saved import scaffold, not a language implementation. The active
  OKF/Lean pre-commit hook also passed with a successful 7-job build of the neutral
  scaffold; the real Git index remained unchanged.

- **Real-world examples**: Added overview and roadmap instructions to illustrate
  pedagogical languages with selected fragments of real-world languages, using
  an open-ended selection. Coverage means possible meaning-preserving elaboration
  into a lineage AST, with data/result encodings and assumptions stated; examples
  and translation sketches are distinguished from general preservation proofs.
  External-language implementations, frontends, and compatibility work remain out
  of scope. Added comparison criteria across existing stage deliverables without
  adding implementation tasks or expanding the lineage.

- **Terminology**: Adopted the user-approved umbrella “logic-based modeling
  languages” in the overview, roadmap, guidance, and scaffold introduction.
  Named programming, querying/specification, and ontology languages as branches.
  Distinguished a DSL specification from a model satisfying it, while recognizing
  the modeling-practice use of “model” for a specification. Preserved the lineage
  and pedagogical-proof goals.

- **Proof pedagogy**: Made proofs about the underlying logical systems an explicit
  overview goal and stage deliverable, alongside language implementation. Proofs
  motivate focused explanations of Lean's proof system, with less introductory
  detail because basic tactic-writing experience is assumed. Synchronized the
  roadmap, project index, and durable guidance; retained the language-driven
  lineage and existing proof gates.

- **Direction**: Following the user's completed first PLAI reading, made logic,
  relational, and ontology languages the project subject. Lean metaprogramming now
  appears as incremental sidenotes serving new language constructs, with no goal
  of comprehensive API coverage.
- **Lineage**: Rewrote the overview and roadmap around finite facts/CQs, Datalog,
  pure Horn search, relational algebra/finite modeling, ALC knowledge bases, and
  RDF/RDFS/SPARQL/SHACL fragments. Diagram arrows distinguish extensions from
  semantic forks and comparisons; optional CLP, ASP, DL/OWL, and graph-query
  extensions have separate activation gates.
- **Plan replacement**: ALC-01 is replaced by O1-01; CTX-DESIGN/CTX-01 concerns are
  integrated into F0-01 and O2-01. SEQ-DESIGN/SEQ-01 are retired as independent
  milestones; whole-block visibility is the initial policy. BND-DESIGN/BND-01
  concerns are attached to Q1-01, P1-01, and M1-01. No old implementation task was
  complete. Existing ALC scaffolds, Lean pins, dependencies, and unrelated edits
  are preserved.
- **Evidence**: Current modules were inspected and contain imports/documentation
  only. Added RS-03 as user-reported reading evidence and LIN-01 as the planning
  deliverable. Implementation and proof acceptance remain future work.
- **Verification**: OKF validation passed, and `bash .githooks/pre-commit` passed
  with a successful 25-job Lean build. No language behavior or new proof was
  exercised by this documentation-only round.

## 2026-10-26

- **Resources**: Recorded the completed PLAI reading-guide deliverable and its source-verification evidence in the combined roadmap/backlog.

- **Simplification**: Consolidated eight overlapping project concepts into the overview and combined roadmap/backlog. Retained essential language choices, source/dependency boundaries, task IDs, and acceptance criteria; working conventions remain in AGENTS.md.

- **Repository cleanup**: Removed dependencies on the original transfer files from current project descriptions, source comments, and README links; implementation acceptance is stated directly in the ALC design contract.

- **Skill maintenance**: Updated the global Lean–OKF skill to defer substantive newcomer README authoring until most work or a substantial deliverable stage is complete. The existing README received only a moved-link repair.

- **Organization**: Consolidated module and dependency planning under project/, digested the ALC design contract, and added theory/research tasks. Moved temporary phase status out of AGENTS.md and deferred the newcomer README.

- **Skill revision**: Renamed the global workflow deliverable to `lean-okf-project` and aligned its acceptance description with Lean research projects.
- **Tooling**: Enabled this checkout's versioned OKF/Lean pre-commit hook and installed the validated global `okf-project-scaffold` skill covering central knowledge organization, roadmap/backlog tracking, article revisions, and verification.
- **Creation**: Established scaffold scope, architecture, stage roadmap, acceptance-based backlog, agent guidance, and the code/article maintenance workflow. Added shared OKF and Lean verification tooling.

- **Creation**: Recorded the documentation-and-import module scaffold, ALC child import relationship, preserved Lean 4.35.0 pin, and zero third-party Lean dependencies.
