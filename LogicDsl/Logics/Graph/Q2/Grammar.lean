import LogicDsl.Logics.Graph.G1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.Q2

declare_syntax_cat q2Triple
syntax ident "(" g1Node "," g1Node "," g1Node ")" : q2Triple

declare_syntax_cat q2Definition
syntax "def" ident "(" ident,* ")" " := " q2Triple (" ∧ " q2Triple)* :
  q2Definition
syntax "def" ident "(" ident,* ")" " := " "π" "(" ident,* ")" ident :
  q2Definition

declare_syntax_cat q2Item
syntax g1Item : q2Item
syntax q2Definition : q2Item
syntax "#query" ident : q2Item

end LogicDsl.Q2
