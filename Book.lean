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

We start with finite relations. A ground atom names a relation and supplies
a value for each argument. The atom holds when the tuple of those values belongs
to the relation. Conjunctive queries combine atoms that can share variables.
An answer supplies values for the requested variables so that all the atoms
hold together. These first languages give us a basis for comparing
several forms of reasoning. Datalog derives facts by applying rules, while
Horn programs search for proofs of a goal. Relational algebra computes
relations from other relations. Constraints on those relations let us search
for a satisfying model within a bound on the size of its domain. Description logics ask which
statements hold in every model of a set of axioms. The graph languages
represent connections as triples and use that representation for inference,
pattern matching, and constraint validation.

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

{includeLiterate "." LogicDsl.Logics.Relational.Q1S.AbstractSyntax "Sorted signatures and formulas" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1S.Grammar "Writing declarations and formulas" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1S.Elaboration "Checking sorts" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1S.Evaluation "Evaluating over sorted domains" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1S.Document "Running a sorted document" (level := 2)}

# Datalog

## Positive rules

{includeLiterate "." LogicDsl.Logics.Relational.D1.AbstractSyntax "Rule syntax trees" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D1.Grammar "Writing rules" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D1.Elaboration "Checking rule variables" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D1.Evaluation "Computing a least fixed point" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D1.Document "Running a reachability program" (level := 3)}

## Stratified negation

{includeLiterate "." LogicDsl.Logics.Relational.D2.AbstractSyntax "Negative premises" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D2.Grammar "Writing negated atoms" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D2.Elaboration "Elaborating negated premises" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D2.Stratification "Checking dependencies" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D2.Evaluation "Evaluating by stratum" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Relational.D2.Document "Running a program with negation" (level := 3)}

# Horn programming

{includeLiterate "." LogicDsl.Logics.Relational.P1.AbstractSyntax "Finite terms and definite clauses" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.P1.Grammar "Writing terms and clauses" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.P1.Elaboration "Checking vocabulary and scope" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.P1.Unification "Unifying finite terms" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.P1.Search "Searching for proofs" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.P1.Document "Querying list membership" (level := 2)}

# Relational modeling

{includeLiterate "." LogicDsl.Logics.Relational.R1.AbstractSyntax "Relation expressions" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.R1.Grammar "Writing relation expressions" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.R1.Elaboration "Checking labels and arity" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.R1.Evaluation "Computing tuples" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.R1.Document "Querying supplied relations" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.R1.Laws "Laws of relational expressions" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.AbstractSyntax "Sentences about relations" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Grammar "Writing constraints" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Elaboration "Checking constraint sentences" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Evaluation "Evaluating a candidate model" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Search "Searching within a scope" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Document "Finding a model" (level := 2)}

# Description logics

## Concepts and roles

{includeLiterate "." LogicDsl.Logics.Description.O1.AbstractSyntax "Concept expressions and inclusions" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O1.Semantics "Interpreting concepts" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O1.Grammar "Writing terminology" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O1.Elaboration "Checking declarations and concept expressions" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O1.Check "Eliminating impossible types" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O1.Document "Checking a concept inclusion" (level := 3)}

## Named individuals

{includeLiterate "." LogicDsl.Logics.Description.O2.AbstractSyntax "Assertions about individuals" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O2.Semantics "Interpreting individual names" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O2.Grammar "Writing assertions" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O2.Elaboration "Resolving individual names" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O2.Check "Assigning types to individuals" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Description.O2.Document "Checking an assertion and its countermodel" (level := 3)}

# Graphs

## Graphs and blank nodes

{includeLiterate "." LogicDsl.Logics.Graph.G1.AbstractSyntax "Nodes and triples" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G1.Semantics "Giving blank nodes witnesses" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G1.Grammar "Writing triples" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G1.Elaboration "Resolving graph names" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G1.Document "Recording a graph" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G1.Answers "Displaying graph terms" (level := 3)}

## Schema inference

{includeLiterate "." LogicDsl.Logics.Graph.G2.AbstractSyntax "Edges, schema statements, and memberships" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G2.Grammar "Writing schema statements" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G2.Elaboration "Resolving names in schema statements" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G2.Evaluation "Closing a graph under schema rules" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.G2.Document "Checking schema consequences" (level := 3)}

## Graph queries

{includeLiterate "." LogicDsl.Logics.Graph.Q2.AbstractSyntax "Patterns and projections" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.Q2.Grammar "Writing graph queries" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.Q2.Elaboration "Resolving pattern variables" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.Q2.Evaluation "Matching and projecting" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.Q2.Document "Querying a graph" (level := 3)}

## Graph validation

{includeLiterate "." LogicDsl.Logics.Graph.V1.AbstractSyntax "Predicates over graph nodes" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.V1.Grammar "Writing validation predicates" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.V1.Elaboration "Resolving validation variables" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.V1.Evaluation "Finding falsifying assignments" (level := 3)}

{includeLiterate "." LogicDsl.Logics.Graph.V1.Document "Validating a graph" (level := 3)}

# Utilities
%%%
tag := "utilities"
number := false
%%%

These listings show how the helpers read DSL names, detect duplicates,
format query answers, and prove that a syntax child is smaller than its
parent. Each chapter explains the helpers as it uses them. The appendix
collects their implementations in one place.

{includeLiterate "." LogicDsl.Utilities.Names "Reading names" (level := 2)}

{includeLiterate "." LogicDsl.Utilities.Answers "Formatting answers" (level := 2)}

{includeLiterate "." LogicDsl.Utilities.Syntax "Smaller syntax children" (level := 2)}
