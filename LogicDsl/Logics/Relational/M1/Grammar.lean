import LogicDsl.Logics.Relational.Q1.Grammar
import LogicDsl.Logics.Relational.R1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
An atom tests a named relation. Membership can also take a relational
expression on the right. A quantifier's body extends to the next delimiter.
-/

namespace LogicDsl.M1

declare_syntax_cat m1Formula
syntax q1Atom : m1Formula
syntax "(" m1Formula ")" : m1Formula
syntax q1Term " ∈ " r1Expr : m1Formula
syntax "(" q1Term,* ")" " ∈ " r1Expr : m1Formula
syntax q1Term " = " q1Term : m1Formula
syntax:60 "¬" m1Formula:60 : m1Formula
syntax:35 m1Formula:36 " ∧ " m1Formula:35 : m1Formula
syntax:30 m1Formula:31 " ∨ " m1Formula:30 : m1Formula
syntax:25 m1Formula:26 " → " m1Formula:25 : m1Formula
syntax "∃ " ident+ ", " m1Formula:0 : m1Formula
syntax "∀ " ident+ ", " m1Formula:0 : m1Formula

end LogicDsl.M1
