import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.G1

/-!
The declaration names the triple relation and labels its three positions.
Only a quoted name can occupy the property position of a recorded triple.
-/
declare_syntax_cat g1Node
syntax str : g1Node
syntax ident : g1Node

declare_syntax_cat g1Triple
syntax ident "(" g1Node "," str "," g1Node ")" : g1Triple

declare_syntax_cat g1Input
syntax f0Decl : g1Input
syntax "def" ident : g1Input
syntax g1Triple : g1Input

declare_syntax_cat g1Item
syntax g1Input : g1Item
syntax "#check" g1Triple : g1Item

end LogicDsl.G1
