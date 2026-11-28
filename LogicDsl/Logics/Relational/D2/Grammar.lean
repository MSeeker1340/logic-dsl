import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A body is a flat, nonempty sequence of literals separated by `∧`.
A literal is an atom or a negated atom. Parentheses enclose the
arguments of each atom, and negated atoms can appear anywhere in the
sequence.
-/

namespace LogicDsl.D2

declare_syntax_cat d2Literal
syntax q1Atom : d2Literal
syntax "¬" q1Atom : d2Literal

declare_syntax_cat d2Body
syntax d2Literal : d2Body
syntax d2Literal " ∧ " d2Body : d2Body

declare_syntax_cat d2Rule
syntax ("∀ " ident+ ", ")? d2Body " → " q1Atom : d2Rule

end LogicDsl.D2
