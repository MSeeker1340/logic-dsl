import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
The written algebra needs to show which relation each operation acts
on. We write selection as `σ(org = "lab") Works` and projection as
`π(person) Works`. A label names a tuple position, while a quoted
string supplies a value directly. For composition we place the dot `·`
between the two relations whose ends we want to match.

Grouping affects the result. If we want to project a person from a
product, we can write `π(person) (Works × Location)`. Without the
parentheses we project from `Works` first, then pair the shorter tuples
with location tuples. The grammar makes that reading precise by giving
projection a higher precedence than product. The postfix sign `⁺` for
positive closure binds even more tightly. Union and difference have the
lowest precedence, so taking the union of two compositions needs no
parentheses. Equal-precedence binary operations group to the left.

A definition starts with the familiar F0 header. An optional expression
after `:=` tells us how to compute the declared relation. Its header
supplies the labels that subsequent expressions will see.
-/

namespace LogicDsl.R1

declare_syntax_cat r1SelectionOperand
syntax ident : r1SelectionOperand
syntax str : r1SelectionOperand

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

declare_syntax_cat r1Decl
syntax f0Decl (" := " r1Expr)? : r1Decl

end LogicDsl.R1
