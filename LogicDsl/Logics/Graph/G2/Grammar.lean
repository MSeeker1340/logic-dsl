import LogicDsl.Logics.Graph.G1.Grammar

set_option doc.verso true

/-!
A schema statement uses a dedicated form so the same property spellings
remain available in ordinary triples. For example,
{lit}`subclass("lab_class", "organization_class")` takes two class
nodes. {lit}`subproperty` instead takes two quoted property names, from
narrower to broader. A {lit}`domain` or {lit}`range` statement pairs a
quoted property with a class node. The former classifies the subject of
a matching edge and the latter classifies its object. Finally,
{lit}`instance_of` puts a node in a class.

The {lit}`&` marks these spellings as keywords in these forms while
keeping them usable as identifiers elsewhere. With
{lit}`behavior := both`, the parser can try the statement keyword and
the ordinary identifier when their forms share a leading word.
-/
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

/-!
A block accepts both G1 inputs and these new assertions. We can
check an ordinary triple or one of the new forms. Once the parser
recognizes the forms, elaboration resolves their node arguments
in the same vocabulary used by the graph.
-/
end LogicDsl.G2
