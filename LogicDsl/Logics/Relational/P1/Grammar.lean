import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
P1 uses Q1's literal and variable syntax and adds constructor applications
as terms. The atom and clause categories carry these recursive terms.
A declaration adds `: Predicate` or `: Constructor` to an F0 declaration header.
-/

namespace LogicDsl.P1

declare_syntax_cat p1Term
syntax q1Term : p1Term
syntax ident "(" p1Term,* ")" : p1Term

declare_syntax_cat p1Atom
syntax ident "(" p1Term,* ")" : p1Atom

declare_syntax_cat p1Body
syntax p1Atom : p1Body
syntax p1Atom " ∧ " p1Body : p1Body

declare_syntax_cat p1Clause
syntax ("∀ " ident+ ", ")? p1Atom : p1Clause
syntax ("∀ " ident+ ", ")? p1Body " → " p1Atom : p1Clause

declare_syntax_cat p1Declaration
syntax f0Decl " : " &"Predicate" : p1Declaration
syntax f0Decl " : " &"Constructor" : p1Declaration

end LogicDsl.P1
