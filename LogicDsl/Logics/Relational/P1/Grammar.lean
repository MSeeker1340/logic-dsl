import Lean.Parser.Extension

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
An application can occur as an atom or as an argument term. The two
categories tell elaboration which kind of symbol to look up.
Declarations use `: Predicate` or `: Constructor` after the argument labels.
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

declare_syntax_cat p1Declaration
syntax "def" ident "(" ident,* ")" " : " &"Predicate" : p1Declaration
syntax "def" ident "(" ident,* ")" " : " &"Constructor" : p1Declaration

end LogicDsl.P1
