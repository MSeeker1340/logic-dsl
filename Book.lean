import VersoManual
import Book.Presentation
import LogicDsl.Utilities.Answers
import LogicDsl.Utilities.Names
import LogicDsl.Utilities.Syntax
import LogicDsl.Logics.Relational.F0
import LogicDsl.Logics.Relational.Q1
import LogicDsl.Logics.Relational.Q1S
import LogicDsl.Logics.Relational.D1
import LogicDsl.Logics.Relational.D2
import LogicDsl.Logics.Relational.P1
import LogicDsl.Logics.Relational.R1
import LogicDsl.Logics.Relational.M1
import LogicDsl.Logics.Description.O1
import LogicDsl.Logics.Description.O2

import LogicDsl.Logics.Graph.G1
import LogicDsl.Logics.Graph.G1.Answers
import LogicDsl.Logics.Graph.G2
import LogicDsl.Logics.Graph.Q2
import LogicDsl.Logics.Graph.V1

open Verso.Genre Manual

#doc (Manual) "Logic DSLs in Lean" =>

A logic specifies a *syntax* for its expressions and a *semantics* that
assigns them meaning. In this book we implement a family of logics as
domain-specific languages (DSLs) in Lean. For each language we connect the
meaning of its expressions to the reasoning procedures we implement.

The languages share a starting point in finite relational facts. Each has a
short name that also identifies its Lean modules. The chapters follow the
branches of this family.

* *Chapter 1 · A language for recording facts.* `F0` declares relations
  and records ground atoms. An atom holds when its tuple of arguments
  belongs to the named relation.
* *Chapter 2 · Conjunctive queries.* `Q1` extends `F0` with variables,
  conjunction, and existential quantification. A query asks which values
  of its output variables make the formula hold.
* *Chapter 3 · Many-sorted facts and queries.* `Q1S` assigns a sort to
  each argument position. Two atoms in a `Q1` formula can share a
  variable. In `Q1S`, the positions it occupies must agree on its sort.
* *Chapter 4 · Datalog.* A second branch from `Q1` adds rules. Positive
  Datalog (`D1`) applies them recursively until no further facts follow.
  Stratified Datalog (`D2`) admits negative premises by arranging rules
  in stages. A negative premise tests whether a tuple is absent from a
  relation whose evaluation is complete.
* *Chapter 5 · Horn programming.* `P1` takes the positive clauses of
  `D1` in a different direction. Terms can have constructors, and a query
  starts a search for a proof. Unification finds substitutions that let a
  clause apply to the current goal.
* *Chapter 6 · Relation algebra and model finding.* Relation algebra (`R1`) expresses
  the joins of `Q1` as operations on relations. `M1` uses those relation
  expressions in constraints and searches for a satisfying model within a
  bound on the size of its domain.
* *Chapter 7 · Description logics.* `O1` reuses the unary and binary relation names
  of `F0` as names for concepts and roles. It asks whether one concept is
  contained in another in every interpretation satisfying the axioms. `O2` extends this
  language with named individuals and assertions about them.
* *Chapter 8 · Graphs.* `G1` changes the representation of facts to
  subject–predicate–object triples. A blank node stands for an object
  whose identity the graph leaves open. Three branches share this graph
  language. `G2` derives triples and class memberships from schema rules.
  `Q2` adapts the shared variables of `Q1` to graph patterns and retains
  repeated answers when distinct matches yield the same output. `V1`
  reports assignments that violate a constraint on the supplied graph.

We assume familiarity with Lean programming, basic tactics, and informal
reasoning with connectives and quantifiers. We introduce formal notation
and Lean metaprogramming as each language requires them. Worked examples
trace the definitions on concrete inputs, and proofs establish properties
that hold across inputs.

The {ref "utilities"}[Utilities appendix] contains the shared helpers.

# A language for recording facts

{includeTutorial "." LogicDsl.Logics.Relational.F0.AbstractSyntax "Signatures and ground atoms" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.F0.Grammar "A written form for facts" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.F0.Elaboration "From surface syntax to an abstract syntax tree" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.F0.Facts "When does an atom hold?" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.F0.Document "Writing a complete program" (level := 2)}

# Conjunctive queries

{includeTutorial "." LogicDsl.Logics.Relational.Q1.AbstractSyntax "From ground atoms to formulas" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1.Grammar "Writing terms and formulas" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1.Elaboration "Elaborating terms and formulas" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1.Evaluation "Finding witnesses and answers" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1.Document "Defining and querying relations" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1.Laws "When can a binder move?" (level := 2)}

# Many-sorted facts and queries

A Q1 signature lets us check how many arguments an atom provides.
We now want the signature to tell us which kinds of objects those
arguments can name. Giving each position that information lets us
check a formula before looking for assignments that satisfy it.

{includeTutorial "." LogicDsl.Logics.Relational.Q1S.AbstractSyntax "Sorted signatures and formulas" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1S.Grammar "Writing declarations and formulas" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1S.Elaboration "Checking sorts" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1S.Evaluation "Evaluating over sorted domains" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.Q1S.Document "Running a sorted document" (level := 2)}

# Datalog

## Positive rules

In Q1 we ask which assignments make a formula true of the facts we have
recorded. Datalog adds *rules*. A rule has premises and a conclusion.
Whenever one assignment makes all the premises true, we can use that
same assignment to conclude a new fact. That fact is then available as
a premise for another application of a rule.

{includeTutorial "." LogicDsl.Logics.Relational.D1.AbstractSyntax "Rule syntax trees" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D1.Grammar "Writing rules" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D1.Elaboration "Checking rule variables" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D1.Evaluation "Computing a least fixed point" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D1.Document "Running a reachability program" (level := 3)}

## Stratified negation

In positive Datalog, once an assignment makes the premises of a rule
true, they stay true as more facts are derived. A *negative premise*
asks whether a particular fact is absent. If a later rule application
derives that fact, the premise no longer holds. To draw a conclusion
from absence, we need to know when a relation is complete.

D2 uses *stratified negation* to give absence that meaning. A
*stratum* is a level at which we evaluate a group of rules. We finish
deriving all the facts at one level before moving to the next. Each
rule runs at the level of its head relation. A positive premise may
refer to that level or an earlier one, so mutually recursive positive
rules can derive facts together. A relation tested by a negative
premise must be complete at an earlier level.

{includeTutorial "." LogicDsl.Logics.Relational.D2.AbstractSyntax "Negative premises" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D2.Grammar "Writing negated atoms" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D2.Elaboration "Elaborating negated premises" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D2.Stratification "Checking dependencies" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D2.Evaluation "Evaluating by stratum" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Relational.D2.Document "Running a program with negation" (level := 3)}

# Horn programming

Horn programming lets us answer a question by working backward from a
claim we want to prove. A *definite Horn clause* has one conclusion
and zero or more premises. If the conclusion fits our claim, the
premises tell us what we still have to prove. A clause with no
premises finishes that branch of the proof when there are no other
claims left to establish.

Consider a list with `"alice"` first and `"bob"` second. Which values
can we put in place of `who` to prove that `who` belongs to this list?
Two clauses capture what we mean by membership. The first says that
the head of a list belongs to it. The head is `"alice"`, so we have
one answer. The second says that an element belongs to a list if it
belongs to the tail. Here the tail is the one-element list containing
`"bob"`. Applying the first clause to that shorter list gives us our
second answer.

In Chapter 4, we could derive every reachable pair because each
position in a pair drew from a finite set of names. Lists change what
can go in an argument. Starting with the empty list, we can put
`"alice"` at the front once, twice, or any number of times. Even a
single name gives us infinitely many finite lists. A membership clause
must cover all of them, while a proof about one particular list should
be able to use its head and tail directly.

We’ll write `nil()` for the empty list and `cons("alice", tail)` for a
list with `"alice"` at the front. Then the first membership clause
reads `∀ x t, Member(x, cons(x, t))`. The two occurrences of `x` do
the work. Whatever value occupies the head position must also occupy
the element position. To see how a clause can express that connection,
we first need a way to represent an argument that has structure of its
own.

{includeTutorial "." LogicDsl.Logics.Relational.P1.AbstractSyntax "Finite terms and definite clauses" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.P1.Grammar "Writing terms and clauses" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.P1.Elaboration "Checking vocabulary and scope" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.P1.Unification "Unifying finite terms" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.P1.Search "Searching for proofs" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.P1.Document "Querying list membership" (level := 2)}

# Relation algebra and model finding
%%%
file := "Relational-modeling"
%%%

*Relation algebra* gives us a language for constructing relations
from relations. We already know how to describe an answer in Q1 by
specifying the conditions its members must satisfy. Suppose we also
want to take a construction apart, name an intermediate result, and
use it in several further constructions. What should each stage
produce so that the next one can use it? In a relation algebra, each
operation returns a relation. Its result can go anywhere a relation
with those positions is expected. Once we can express a construction
in different ways, we can ask whether changing it preserves its
members for every choice of the original facts. This is what the laws
of the algebra will let us prove.

Consider employment and location. A pair in `Works` tells us where a
person works, and a pair in `Located` tells us the country of a
workplace. Their *composition*, written `Works · Located`, contains
a person and a country whenever some workplace connects them. If
Alice works at the lab and the lab is in New Zealand, the lab
witnesses the pair Alice and New Zealand. If the clinic also connects
Alice to New Zealand, there are two witnesses for that same pair.
The country relation keeps the pair once. We can name it `InCountry`
and use it without knowing which workplace supplied the connection.

How could we construct that relation out of simpler operations?
Answering this will give us our first expressions in R1. Later we
will use the same algebra in a second way. Given requirements on a
computed relation, M1 will search for primitive relations whose
tuples make those requirements hold.

{includeTutorial "." LogicDsl.Logics.Relational.R1.AbstractSyntax "Relation expressions" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.R1.Grammar "Writing relation expressions" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.R1.Elaboration "Checking labels and arity" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.R1.Evaluation "Computing tuples" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.R1.Document "Querying supplied relations" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.R1.Laws "Laws of relational expressions" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.M1.AbstractSyntax "Sentences about relations" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.M1.Grammar "Writing constraints" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.M1.Elaboration "Checking constraint sentences" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.M1.Evaluation "Evaluating a candidate model" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.M1.Search "Searching within a scope" (level := 2)}

{includeTutorial "." LogicDsl.Logics.Relational.M1.Document "Finding a model" (level := 2)}

# Description logics

A *description logic* describes classes of elements and relationships
between them. An *ontology* uses those descriptions to state what
must hold in an interpretation. In Chapter 6, M1 searched for a
model within a supplied scope. Here we ask whether a claim follows
from the ontology. This is *entailment*. The claim must hold in
every interpretation that satisfies the ontology, across any
nonempty domain. One model that satisfies the ontology and
falsifies the claim is enough to refute entailment.

We first use O1 to describe classes through the relationships their
members have and to state inclusions between those classes. The
employment example follows a workplace witness through an inclusion.
O2 adds names for individuals and assertions about them. A parent
example will show how an ontology can require a witness for Alice
and still leave the identity of that witness open.

## Concepts and roles

In O1, a *concept* describes a class of elements and a *role*
describes a relation between pairs of elements. We can use a role
to form a concept such as the class of elements that work at some
organization. Once we can describe that class, we can require all
members of the lab staff to belong to it.

{includeTutorial "." LogicDsl.Logics.Description.O1.AbstractSyntax "Concept expressions and inclusions" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O1.Semantics "Interpreting concepts" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O1.Grammar "Writing terminology" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O1.Elaboration "Checking declarations and concept expressions" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O1.Check "Eliminating impossible types" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O1.Document "Checking a concept inclusion" (level := 3)}

## Named individuals

An *individual name* lets us state membership or a relationship
about a particular element. An inclusion applies to Alice if she
belongs to its left-hand concept. O2 gives us a way to state that
premise and ask what it entails about her.

{includeTutorial "." LogicDsl.Logics.Description.O2.AbstractSyntax "Assertions about individuals" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O2.Semantics "Interpreting individual names" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O2.Grammar "Writing assertions" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O2.Elaboration "Resolving individual names" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O2.Check "Assigning types to individuals" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Description.O2.Document "Checking an assertion and its countermodel" (level := 3)}

# Graphs

A *graph* records relationships as labeled, directed edges. An edge
can say that Alice works at a workplace, and another can say where
that same workplace is located. This representation gives us a
common input for three questions. What follows from the graph and its
schema? Which assignments match a pattern of edges? Which assignments
violate a requirement on the supplied graph?

## Graphs and blank nodes

A *blank node* lets several edges refer to the same object while
leaving its identity open. G1 uses a blank node to connect Alice's
employment edge with an edge giving the workplace's location.

{includeTutorial "." LogicDsl.Logics.Graph.G1.AbstractSyntax "Nodes and triples" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G1.Semantics "Giving blank nodes witnesses" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G1.Grammar "Writing triples" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G1.Elaboration "Resolving graph names" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G1.Document "Recording a graph" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G1.Answers "Displaying graph terms" (level := 3)}

## Schema inference

A *schema* describes how classes and edge labels are related. G2
uses those descriptions to derive new edges and memberships. A rule
about affiliations can classify a workplace once we have derived an
affiliation edge to it.

{includeTutorial "." LogicDsl.Logics.Graph.G2.AbstractSyntax "Edges, schema statements, and memberships" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G2.Grammar "Writing schema statements" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G2.Elaboration "Resolving names in schema statements" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G2.Evaluation "Closing a graph under schema rules" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.G2.Document "Checking schema consequences" (level := 3)}

## Graph queries

A *graph query* finds assignments that agree with a pattern of edges.
Q2 keeps track of every match, so two matches can give the same
visible answer after we choose which values to show.

{includeTutorial "." LogicDsl.Logics.Graph.Q2.AbstractSyntax "Patterns and projections" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.Q2.Grammar "Writing graph queries" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.Q2.Elaboration "Resolving pattern variables" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.Q2.Evaluation "Matching and projecting" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.Q2.Document "Querying a graph" (level := 3)}

## Graph validation

*Validation* finds assignments under which a requirement fails on
the supplied graph. V1 can report a person whose project assignment
calls for an employer edge when that edge is missing.

{includeTutorial "." LogicDsl.Logics.Graph.V1.AbstractSyntax "Predicates over graph nodes" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.V1.Grammar "Writing validation predicates" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.V1.Elaboration "Resolving validation variables" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.V1.Evaluation "Finding falsifying assignments" (level := 3)}

{includeTutorial "." LogicDsl.Logics.Graph.V1.Document "Validating a graph" (level := 3)}

# Utilities
%%%
tag := "utilities"
number := false
%%%

These listings show how the helpers read DSL names, detect duplicates,
format query answers, and prove that a syntax child is smaller than its
parent. Each chapter explains the helpers as it uses them. The appendix
collects their implementations in one place.

{includeListing "." LogicDsl.Utilities.Names "Reading names" (level := 2)}

{includeListing "." LogicDsl.Utilities.Answers "Formatting answers" (level := 2)}

{includeListing "." LogicDsl.Utilities.Syntax "Smaller syntax children" (level := 2)}
