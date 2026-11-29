import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
An application can occur as an atom or as an argument term. The two
categories tell elaboration which kind of symbol to look up.
-/

namespace LogicDsl.P1

declare_syntax_cat p1Term
syntax str : p1Term
syntax ident : p1Term
syntax ident "(" p1Term,* ")" : p1Term

declare_syntax_cat p1Atom
syntax ident "(" p1Term,* ")" : p1Atom

declare_syntax_cat p1Body
syntax p1Atom : p1Body
syntax p1Atom " ∧ " p1Body : p1Body

declare_syntax_cat p1Clause
syntax ("∀ " ident+ ", ")? p1Atom : p1Clause
syntax ("∀ " ident+ ", ")? p1Body " → " p1Atom : p1Clause

end LogicDsl.P1
