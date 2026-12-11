import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Postfix closure binds most tightly. Selection and projection come next,
then product and composition, then union and difference.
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
