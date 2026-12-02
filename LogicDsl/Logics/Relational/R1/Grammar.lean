import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Postfix `⁺` binds more tightly than projection. Both bind more tightly
than composition, which binds more tightly than union and difference.
-/

namespace LogicDsl.R1

declare_syntax_cat r1Expr
syntax ident : r1Expr
syntax "(" r1Expr ")" : r1Expr
syntax:70 "π" "(" ident,* ")" r1Expr:70 : r1Expr
syntax:80 r1Expr:80 "⁺" : r1Expr
syntax:60 r1Expr:60 " · " r1Expr:61 : r1Expr
syntax:50 r1Expr:50 " ∪ " r1Expr:51 : r1Expr
syntax:50 r1Expr:50 " ∖ " r1Expr:51 : r1Expr

declare_syntax_cat r1Decl
syntax f0Decl (" := " r1Expr)? : r1Decl

end LogicDsl.R1
