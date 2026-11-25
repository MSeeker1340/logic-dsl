import VersoManual
import LogicDsl.Logics.Relational.F0

open Verso.Genre Manual

#doc (Manual) "Logic DSLs in Lean" =>

Build a language for recording facts and asking questions about them.
The first chapter starts with relations and ends with a working language
embedded in Lean.

# A language for recording facts

{includeLiterate "." LogicDsl.Logics.Relational.F0.AbstractSyntax "Signatures and ground atoms" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Grammar "A written form for facts" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Elaboration "From surface syntax to an F0 abstract syntax tree" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Facts "When does an atom hold?" (level := 2)}

{includeLiterate "." LogicDsl.Logics.Relational.F0.Document "Writing a complete F0 program" (level := 2)}
