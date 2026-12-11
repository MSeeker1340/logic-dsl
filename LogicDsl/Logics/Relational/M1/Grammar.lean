import LogicDsl.Logics.Relational.Q1.Grammar
import LogicDsl.Logics.Relational.R1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Membership connects the formula language to the algebra. We can write
`Person(p)` to test a named relation. We also want to test a computed
relation directly, so we admit a relation expression after the
membership sign `∈`. A single term suffices for a unary relation, while
parentheses group the terms of a tuple. Empty parentheses test the
empty tuple in a relation with zero positions. Thus
`("start", "end") ∈ Edge⁺` says that a positive path connects these
endpoints.

To require employment of every person we write
`∀ p, Person(p) → p ∈ Employed`. The implication lies inside the
quantifier's body, so both occurrences of `p` refer to the same binder.
Negation binds most tightly among the connectives, followed by
conjunction, disjunction, and implication. An implication admits
another implication in its right operand, so a chain of implications
groups to the right.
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
