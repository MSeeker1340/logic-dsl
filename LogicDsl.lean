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
import LogicDsl.Logics.Graph.G2
import LogicDsl.Logics.Graph.Q2
import LogicDsl.Logics.Graph.V1

/-!
# Logic DSL project

Build a language for finite relational facts in `LogicDsl.Logics.Relational.F0`,
then extend it with conjunctive queries in `LogicDsl.Logics.Relational.Q1`,
sorts in `LogicDsl.Logics.Relational.Q1S`, and recursive rules in
`LogicDsl.Logics.Relational.D1` and `LogicDsl.Logics.Relational.D2`.
`LogicDsl.Logics.Relational.P1` adds compound terms and searches for proofs.
`LogicDsl.Logics.Relational.R1` evaluates relational expressions, and
`LogicDsl.Logics.Relational.M1` searches for bounded models of constraints.
`LogicDsl.Logics.Description.O1` checks concept inclusions, and
`LogicDsl.Logics.Description.O2` adds assertions about named individuals. The graph languages record triples,
materialize selected schema rules, match graph patterns, and report violations.
-/
