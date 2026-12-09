import LogicDsl.Logics.Graph.G1.Grammar

set_option doc.verso true

namespace LogicDsl.G2

declare_syntax_cat g2Assertion (behavior := both)
syntax &"instance_of" "(" g1Node "," g1Node ")" : g2Assertion
syntax &"subclass" "(" g1Node "," g1Node ")" : g2Assertion
syntax &"subproperty" "(" str "," str ")" : g2Assertion
syntax &"domain" "(" str "," g1Node ")" : g2Assertion
syntax &"range" "(" str "," g1Node ")" : g2Assertion

declare_syntax_cat g2Item
syntax g1Input : g2Item
syntax g2Assertion : g2Item
syntax "#check" g1Triple : g2Item
syntax "#check" g2Assertion : g2Item

end LogicDsl.G2
