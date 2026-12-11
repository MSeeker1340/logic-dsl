import LogicDsl.Logics.Relational.Q1.Grammar
import LogicDsl.Logics.Relational.R1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Constraint notation must let us say which objects we mean, what relation
they must belong to, and how widely each binder applies. We already have
useful notation for each ingredient. A quoted Q1 term names an object,
an unquoted term refers to a variable, and an R1 expression describes a
relation. The new grammar gives these ingredients places in a sentence.

For a named relation we can keep writing `Person(p)`. For a computed
relation we need a place for the whole construction. Write
`p ∈ π(person) Works` to say that p belongs to the projection. The
membership sign separates a term from an expression with its own
operators and grouping. For a binary relation we put a tuple on the
left. Thus `("start", "end") ∈ Edge⁺` asks for a path even when the
endpoints have no direct edge. Parentheses on the left collect the
tuple's terms. Empty parentheses supply the unique tuple of arity zero.

Our employment requirement reads `∀ p, Person(p) → p ∈ Employed`. Read
it one object at a time. If that object belongs to Person, the same
object must occur in Employed. An object outside Person satisfies the
implication regardless of its employment. This is why the implication
must lie inside the quantifier. Parenthesizing the quantifier around
only its premise would leave the last occurrence of p without a binder.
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

/-!
The `:0` after a binder admits a whole formula as its body, including an
implication. Among connectives, negation binds tightest, then
conjunction, disjunction, and finally implication. As in R1, the numbers
on the operands specify which side may contain another operator at the
same precedence. Here the right side admits one, so a chain of
implications groups to the right.

The grammar can recognize a tuple and a relation expression without
knowing how many positions that expression will produce. It can also
recognize the spelling of a variable without knowing whether a binder
introduced it. We now have to settle both questions before a model can
be asked to satisfy the sentence.
-/

end LogicDsl.M1
