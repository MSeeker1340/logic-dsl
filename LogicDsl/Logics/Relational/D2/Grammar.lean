import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
We want to write `Reach(x, z) ∧ ¬Blocked(z) → Allowed(x, z)` after the
universal prefix. The symbol ¬ applies to the one atom that follows
it. Each place in the body can therefore hold a literal, meaning
either an atom or its negation. Both use Q1's argument syntax. The
head still names a single fact to derive.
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
