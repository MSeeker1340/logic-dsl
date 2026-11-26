import VersoManual
import LogicDsl.Utilities.Answers
import LogicDsl.Utilities.Names
import LogicDsl.Logics.Relational.F0

open Verso.Genre Manual

#doc (Manual) "Logic DSLs in Lean" =>

Build a language for recording facts and asking questions about them.
The first chapter starts with relations and ends with a working language
embedded in Lean.

For the implementation of the shared helpers, see the
{ref "utilities"}[Utilities appendix].

# A language for recording facts

{includeLiterate "." LogicDsl.Logics.Relational.F0.AbstractSyntax "Signatures and ground atoms" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Grammar "A written form for facts" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Elaboration "From surface syntax to an abstract syntax tree" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Facts "When does an atom hold?" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Document "Writing a complete program" (level := 2)}

# Utilities
%%%
tag := "utilities"
number := false
%%%

These listings show how the shared helpers read DSL names, detect
duplicates, and format query answers. Each chapter explains what a
helper does at its first use, so you can skip this appendix and still
follow the implementation.

{includeLiterate "." LogicDsl.Utilities.Names "Reading names" (level := 2)}

{includeLiterate "." LogicDsl.Utilities.Answers "Formatting answers" (level := 2)}
