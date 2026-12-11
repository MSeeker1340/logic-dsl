import Lean.Parser.Extension

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O1

/-!
A restriction takes a role name and a filler expression. We give
`∃` and `∀` tighter precedence than conjunction and disjunction.
In `∃ Works.Organization ∧ LabStaff`, the conjunction applies
`LabStaff` to the current element. In
`∃ Works . (Organization ∧ LabStaff)`, the parentheses move that
test to the workplace. The filler can also be a constant, as in
`∃ Works.⊤`. The parser retains the grouping so elaboration can
put the right expression in the filler.
-/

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
Lean reads a dotted pair such as `Works.Organization` as a single
identifier. The compact productions accept the identifier and let
elaboration resolve its two names separately. The other productions
use an explicit dot and accept a full filler expression.
-/

syntax:60 "∃ " ident : o1Concept
syntax:60 "∀ " ident : o1Concept

/-!
A declaration introduces a name and uses argument labels to
indicate its kind. `def Organization(org)` introduces a concept,
and `def Works(person, org)` introduces a role. The labels show
the number and intended order of the positions. Only concepts can
have a body. A concept body uses the preceding vocabulary without
binding those labels. After the two declarations,
`def Employed(person) := ∃ Works.Organization` can give an
abbreviation for the restriction. Inclusions relate
two expressions with `⊑` and supply requirements on the
interpretation. The grammar recognizes these forms. The
vocabulary used at each occurrence determines which names are
valid there.
-/

declare_syntax_cat o1Decl
syntax "def" ident "(" ident,* ")" (" := " o1Concept)? : o1Decl

declare_syntax_cat o1Inclusion
syntax o1Concept " ⊑ " o1Concept : o1Inclusion

end LogicDsl.O1
