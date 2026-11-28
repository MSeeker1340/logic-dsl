import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A universal prefix scopes variable names over the premises and the head.
A ground rule can omit the prefix. The head must be a single atom.
-/

namespace LogicDsl.D1

declare_syntax_cat d1Atom
syntax ident "(" q1Term,* ")" : d1Atom

declare_syntax_cat d1Body
syntax d1Atom : d1Body
syntax "(" d1Body ")" : d1Body
syntax:35 d1Body:36 " ∧ " d1Body:35 : d1Body

declare_syntax_cat d1Rule
syntax ("∀ " ident+ ", ")? d1Body " → " d1Atom : d1Rule

end LogicDsl.D1
