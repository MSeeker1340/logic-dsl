import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
The surface grammar distinguishes a named node from a blank handle by
spelling. We write {lit}`"workplace"` for a named node and use the bare
identifier {lit}`workplace` after declaring it with
{lit}`def workplace`. Using it in two triples joins their edges at the
same graph node.

The triple relation itself reuses F0's declaration grammar. We can write
{lit}`def OrgGraph(subject, property, object)` to name the relation and
label its fixed positions. In
{lit}`OrgGraph("alice", "works_at", workplace)`, {lit}`OrgGraph` names
the document's triple relation and {lit}`"works_at"` labels this edge. A
property name needs no declaration. The middle slot takes a quoted
property, and the two endpoint slots accept either node spelling.
-/
namespace LogicDsl.G1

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

/-!
The parser recognizes the two declaration forms and the shape of a
triple. Elaboration can now check which names a document actually
introduced and whether the relation has three distinct labels.
-/
end LogicDsl.G1
