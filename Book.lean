import VersoManual
import LogicDsl.Utilities.Answers
import LogicDsl.Utilities.Names
import LogicDsl.Logics.Relational.F0
import LogicDsl.Logics.Relational.Q1

open Verso.Genre Manual

#doc (Manual) "Logic DSLs in Lean" =>

Build a language for recording facts and asking questions about them.
The first chapter starts with relations and ends with a working language
embedded in Lean. The second chapter adds questions that ask which
values make a formula hold.

For the implementation of the shared helpers, see the
{ref "utilities"}[Utilities appendix].

# A language for recording facts

{includeLiterate "." LogicDsl.Logics.Relational.F0.AbstractSyntax "Signatures and ground atoms" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Grammar "A written form for facts" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Elaboration "From surface syntax to an abstract syntax tree" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Facts "When does an atom hold?" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Document "Writing a complete program" (level := 2)}

# Conjunctive queries

{includeLiterate "." LogicDsl.Logics.Relational.Q1.AbstractSyntax "From ground atoms to formulas" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Grammar "Writing terms and formulas" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Elaboration "Reading formulas in context" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Evaluation "Finding witnesses and answers" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Document "Querying a defined relation as facts change" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.Q1.Laws "When can a binder move?" (level := 2)}

# Utilities
%%%
tag := "utilities"
number := false
%%%

These listings show how the shared helpers read DSL names, detect
duplicates, and format query answers. The chapters explain what each
helper does at its first use, so you can skip this appendix and still
follow either implementation.

{includeLiterate "." LogicDsl.Utilities.Names "Reading names" (level := 2)}

{includeLiterate "." LogicDsl.Utilities.Answers "Formatting answers" (level := 2)}
