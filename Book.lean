import VersoManual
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

open Verso.Genre Manual

#doc (Manual) "Logic DSLs in Lean" =>

We will build a language for recording facts and asking questions about them.
The first chapter starts with relations and ends with a working language
embedded in Lean. The second chapter adds questions that ask which
values make a formula hold.

The {ref "utilities"}[Utilities appendix] contains the shared helpers.

# A language for recording facts

{includeLiterate "." LogicDsl.Logics.Relational.F0.AbstractSyntax "Signatures and ground atoms" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Grammar "A written form for facts" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Elaboration "From surface syntax to an abstract syntax tree" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Facts "When does an atom hold?" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Document "Writing a complete program" (level := 2)}

# Conjunctive queries

{includeLiterate "." LogicDsl.Logics.Relational.Q1.AbstractSyntax "From ground atoms to formulas" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Grammar "Writing terms and formulas" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Elaboration "Elaborating terms and formulas" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Evaluation "Finding witnesses and answers" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Document "Defining and querying relations" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Laws "When can a binder move?" (level := 2)}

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

## Sidenote on relational database design

Suppose the clinic moves to another country. Alice and Bob both work there.
In the employment example, we can change the clinic's country in `Located`
once. The next `InCountry` query uses the new country for both clinic
employees. Alice also keeps her New Zealand result through the lab.
Storing employment and location separately saves us from repeating the
clinic's country for every employee. This illustrates how Codd's relational
model uses operations on relations to reason about redundancy. [Codd's 1970 paper](https://research.ibm.com/publications/a-relational-model-of-data-for-large-shared-data-banks)

In SQL, we can store the same facts as rows in two tables, `works(person, org)`
and `located(org, country)`. For instance, `Works("alice", "lab")` gives
one row of `works` with `alice` in the `person` column and `lab` in the
`org` column. With all the example facts in place, the query below computes
`Works · Located`.
`AS` gives each table a short name, so `w.person` means the `person`
column of `works`. `JOIN … ON` matches rows with the same organization.
`SELECT` keeps the person and country from each match.

```
SELECT DISTINCT w.person, l.country
FROM works AS w
JOIN located AS l ON w.org = l.org;
```

Before the clinic moves, Alice's lab and clinic matches both yield the row
`('alice', 'nz')`. Plain `SELECT` returns both copies. `SELECT DISTINCT`
keeps one copy of each person–country pair, as R1 does. The same idea
handles `π(person) Works`. In SQL, `SELECT DISTINCT person FROM works`
keeps each person once, even if they work at several organizations.
[PostgreSQL SELECT reference](https://www.postgresql.org/docs/18/sql-select.html)

{includeLiterate "." LogicDsl.Logics.Relational.M1.AbstractSyntax "Sentences about relations" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Grammar "Writing constraints" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Elaboration "Checking constraint sentences" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Evaluation "Evaluating a candidate model" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Search "Searching within a scope" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.M1.Document "Finding a model" (level := 2)}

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
