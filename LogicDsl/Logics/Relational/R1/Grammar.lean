import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Algebraic notation should let us see the operands of a construction and
recover the order in which to apply its operations. In a long product,
counting positions by hand would make an expression depend on every
label preceding the one we want. We let authors refer to positions by
label. Quotation marks distinguish the object named lab from a position
whose value we must read.

Write `σ(org = "lab") Works` for selection. The Greek letter sigma
introduces the test, and the expression that follows supplies the tuples
to test. In `π(person) Works`, pi introduces the positions to extract.
The resulting relation has one position. A product needs two input
relations, so we put its sign between them, as in `Works × Location`.
The language must decide how these forms combine even when the author
omits parentheses.
-/

namespace LogicDsl.R1

declare_syntax_cat r1SelectionOperand
syntax ident : r1SelectionOperand
syntax str : r1SelectionOperand

/-!
Compare `π(person) Works × Location` with
`π(person) (Works × Location)`. Under the first reading we keep only the
person position from employment, then attach the two positions of each
location tuple. A result still contains the site's name and country.
Under the second we build the product first and retain only its person.
Parentheses thus change even the number of output positions. Our
convention is that a prefix selection or projection takes the nearby
operand. Parentheses extend that operand to a product.

The grammar gives the tighter operation a larger number. At level 60 the
dot for composition and the sign for product take a level-60 expression
on the left and require level 61 on the right. A second level-60
operator consequently extends the expression on the left. Union and
difference group the same way at level 50. Postfix closure binds at
level 80, so projecting from `Edge⁺` forms the paths before dropping a
position.
-/

declare_syntax_cat r1Expr
syntax ident : r1Expr
syntax "(" r1Expr ")" : r1Expr
syntax:70 "σ" "(" r1SelectionOperand " = " r1SelectionOperand ")"
  r1Expr:70 : r1Expr
syntax:70 "π" "(" ident,* ")" r1Expr:70 : r1Expr
syntax:80 r1Expr:80 "⁺" : r1Expr
syntax:60 r1Expr:60 " · " r1Expr:61 : r1Expr
syntax:60 r1Expr:60 " × " r1Expr:61 : r1Expr
syntax:50 r1Expr:50 " ∪ " r1Expr:51 : r1Expr
syntax:50 r1Expr:50 " ∖ " r1Expr:51 : r1Expr

/-!
We can name any of these stages with the declaration syntax readers
already know. The optional body after `:=` computes the result whose
positions the header labels. This gives renaming a simple spelling. In
`def Location(site, country) := Located`, a later expression can refer
to the first output position as `site`. To accept that definition we
still have to check that the body really has two positions.
-/

declare_syntax_cat r1Decl
syntax f0Decl (" := " r1Expr)? : r1Decl

end LogicDsl.R1
