import Lean.Parser.Extension

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O1

declare_syntax_cat o1Concept
syntax ident : o1Concept
syntax "⊤" : o1Concept
syntax "⊥" : o1Concept
syntax "(" o1Concept ")" : o1Concept
syntax:60 "¬" o1Concept:60 : o1Concept
syntax:35 o1Concept:36 " ∧ " o1Concept:35 : o1Concept
syntax:30 o1Concept:31 " ∨ " o1Concept:30 : o1Concept
syntax:60 "∃ " ident "." o1Concept:60 : o1Concept
syntax:60 "∀ " ident "." o1Concept:60 : o1Concept

/-!
Lean reads a dotted pair such as `Works.Organization` as a single identifier.
The compact productions let elaboration resolve its two names separately.
-/

syntax:60 "∃ " ident : o1Concept
syntax:60 "∀ " ident : o1Concept

declare_syntax_cat o1Decl
syntax "def" ident "(" ident,* ")" (" := " o1Concept)? : o1Decl

declare_syntax_cat o1Inclusion
syntax o1Concept " ⊑ " o1Concept : o1Inclusion

declare_syntax_cat o1Evidence
syntax "using " term : o1Evidence
syntax "with " &"countermodel" term : o1Evidence

end LogicDsl.O1
