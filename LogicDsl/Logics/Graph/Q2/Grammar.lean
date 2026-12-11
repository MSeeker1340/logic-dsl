import LogicDsl.Logics.Graph.G1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A written triple pattern admits a variable in any slot. We reuse G1's
quoted names and bare identifiers, with bare identifiers standing for
variables in a pattern. The property slot accepts both. For example,
{lit}`OrgGraph(person, property, "lab")` could bind both {lit}`person`
and {lit}`property`. A recorded triple still requires a quoted property.

A pattern definition binds variables in its header and joins one or more
patterns with {lit}`∧`. A projection definition uses {lit}`π`, read
“project,” followed by the output columns and an earlier query name. For
instance, {lit}`def StaffInNewZealand(person) := π(person) StaffMatches`
keeps just the person from each match of {lit}`StaffMatches`. The block
accepts G1 items, including triple checks, and adds {lit}`#query` to ask
for rows by name.
-/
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

/-!
These forms tell us where variables and output columns can appear.
Elaboration checks whether the definition gives them meaning.
-/
end LogicDsl.Q2
