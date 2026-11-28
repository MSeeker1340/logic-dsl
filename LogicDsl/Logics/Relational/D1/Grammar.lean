import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A universal prefix scopes variable names over the premises and the head.
A ground rule can omit the prefix. A body is a flat, nonempty sequence
of atoms separated by `∧`. Conjunction is associative, so the sequence
needs no grouping. Parentheses in a body enclose an atom's arguments.
The head is a single atom.
-/

namespace LogicDsl.D1

declare_syntax_cat d1Body
syntax q1Atom : d1Body
syntax q1Atom " ∧ " d1Body : d1Body

declare_syntax_cat d1Rule
syntax ("∀ " ident+ ", ")? d1Body " → " q1Atom : d1Rule

end LogicDsl.D1
