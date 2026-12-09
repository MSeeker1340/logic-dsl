import LogicDsl.Logics.Graph.G1.Grammar

set_option doc.verso true

namespace LogicDsl.V1

declare_syntax_cat v1Formula
syntax g1Triple : v1Formula
syntax "(" v1Formula ")" : v1Formula
syntax:35 v1Formula:36 " ∧ " v1Formula:35 : v1Formula
syntax:25 v1Formula:26 " → " v1Formula:25 : v1Formula
syntax "∃ " ident ", " v1Formula:0 : v1Formula

declare_syntax_cat v1Definition
syntax "def" ident "(" ident,* ")" " := " v1Formula : v1Definition

declare_syntax_cat v1Item
syntax g1Item : v1Item
syntax v1Definition : v1Item
syntax "#validate" ident : v1Item

end LogicDsl.V1
