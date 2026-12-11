import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A constructor application lets us write the parts of a value inside a
term. How should the grammar read `Member(x, cons(x, t))`? The outer
application is an atom, something we can ask to prove. Inside it,
`cons(x, t)` occupies a term position. The two applications can use the
same punctuation because their positions tell the parser which category
to read.

We keep Q1’s terms for bare variables and quoted literals. For a
constructor we admit a name followed by parentheses containing zero or
more terms. That recursion lets us put another `cons` in the tail
position. The parentheses in `nil()` matter even with no arguments. A
bare `nil` would be read as a variable.
-/

namespace LogicDsl.P1

declare_syntax_cat p1Term
syntax q1Term : p1Term
syntax ident "(" p1Term,* ")" : p1Term

declare_syntax_cat p1Atom
syntax ident "(" p1Term,* ")" : p1Atom

/-!
The clause `∀ x y t, Member(x, t) → Member(x, cons(y, t))` has one
premise to the left of the arrow and one head to its right. We can add
another premise with `∧`, so the body grammar reads an atom followed, if
necessary, by the rest of the conjunction. A fact needs only the head.
Either form can begin by binding variables for the whole clause. Without
a prefix, the clause must have no variable occurrences.
-/

declare_syntax_cat p1Body
syntax p1Atom : p1Body
syntax p1Atom " ∧ " p1Body : p1Body

declare_syntax_cat p1Clause
syntax ("∀ " ident+ ", ")? p1Atom : p1Clause
syntax ("∀ " ident+ ", ")? p1Body " → " p1Atom : p1Clause

/-!
An application in argument position uses its name as a constructor. To
check that use we also need its declared role. We reuse F0’s declaration
header and add a role after it, as in
`def cons(head, tail) : Constructor`. A predicate declaration has the
same header with the role `Predicate`. We can now distinguish a
misspelled constructor or a misplaced predicate when we interpret the
parsed clause. Lean’s `&` lets the parser recognize a role word here
while leaving it available as an identifier elsewhere.
-/

declare_syntax_cat p1Declaration
syntax f0Decl " : " &"Predicate" : p1Declaration
syntax f0Decl " : " &"Constructor" : p1Declaration

end LogicDsl.P1
