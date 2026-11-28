import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Negation applies to an individual atom in a rule body. It can occur
anywhere among the premises.
-/

namespace LogicDsl.D2

declare_syntax_cat d2Body
syntax q1Atom : d2Body
syntax "¬" q1Atom : d2Body
syntax "(" d2Body ")" : d2Body
syntax:35 d2Body:36 " ∧ " d2Body:35 : d2Body

declare_syntax_cat d2Rule
syntax ("∀ " ident+ ", ")? d2Body " → " q1Atom : d2Rule

end LogicDsl.D2
