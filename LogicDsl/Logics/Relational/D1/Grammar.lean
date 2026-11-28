import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A universal prefix scopes variable names over the premises and the head.
A ground rule can omit the prefix. The body uses Q1's binder free
conjunctions, and the head must be a single atom.
-/

namespace LogicDsl.D1

declare_syntax_cat d1Rule
syntax ("∀ " ident+ ", ")? q1Conjunction " → " q1Atom : d1Rule

end LogicDsl.D1
