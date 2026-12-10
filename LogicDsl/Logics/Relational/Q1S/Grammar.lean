import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
We need written declarations to distinguish introducing a sort from
introducing an object of that sort. Inside the same `dsl` block
structure as F0, `def Person : Sort;` introduces a sort and
`def alice : Person;` declares a constant. The word `Sort` is part of
this DSL's declaration syntax. A fact relation gives a previously
declared sort for every position. After also declaring
`def Organization : Sort;`, we can write
`def Works(person: Person, org: Organization);`.

A definition parameter or existential binder can get its sort from a
position it occupies in the body. We let the writer omit an annotation
when a bound occurrence supplies the sort. A binder without such
an occurrence needs an annotation because evaluation still needs
candidate values for the existential or output position. In a header,
write `person : Person`. After `∃`, write `(person : Person)`.
The parser accepts annotated and bare parameters. A fact relation has
no body to infer sorts from, so elaboration requires annotations on
its header.
-/

namespace LogicDsl.Q1S

declare_syntax_cat q1sParameter
syntax ident : q1sParameter
syntax ident ":" ident : q1sParameter

declare_syntax_cat q1sBinder
syntax ident : q1sBinder
syntax "(" ident ":" ident ")" : q1sBinder

/-!
Q1 marked constants with quotes. In Q1S, the constant declarations
give the checker another way to recognize them, so we can write them
as identifiers. A variable can have the same spelling. In a formula
we look first for the nearest visible binder and then for a declared
constant. An identifier that resolves neither way is an error. In a
ground fact such as `Works(alice, lab);`, both arguments must be
declared constants.

Conjunction, parentheses, and existential scope work as in Q1.
The new binder category lets us use annotations while keeping Q1's
sequence of binders before the comma. For example,
`∃ person, Works(person, lab)` learns the sort from the first
argument of `Works`. In `∃ (person : Person), Works(alice, lab)`,
the body never mentions `person`, so the annotation supplies its
sort.
-/

declare_syntax_cat q1sTerm
syntax ident : q1sTerm

declare_syntax_cat q1sFormula
syntax ident "(" q1sTerm,* ")" : q1sFormula
syntax "(" q1sFormula ")" : q1sFormula
syntax:35 q1sFormula:36 " ∧ " q1sFormula:35 : q1sFormula
syntax "∃ " q1sBinder+ ", " q1sFormula:0 : q1sFormula

/-!
A relation header may introduce a fact relation or continue with
`:=` and a formula. The independent fact and request forms keep
their roles from Q1.
-/

declare_syntax_cat q1sRelationDecl
syntax "def" ident "(" q1sParameter,* ")" (" := " q1sFormula)? :
  q1sRelationDecl
declare_syntax_cat q1sFact
syntax ident "(" ident,* ")" : q1sFact

declare_syntax_cat q1sItem
syntax "def" ident ":" "Sort" : q1sItem
syntax "def" ident ":" ident : q1sItem
syntax q1sRelationDecl : q1sItem
syntax q1sFact : q1sItem
syntax "#check" q1sFormula : q1sItem
syntax "#query" ident : q1sItem

/-!
Several fragments recognize `dsl { … }`. For example, a block with
only a named request can match more than one grammar. As in Q1,
parser priority controls which form Lean tries first. Q1S uses low
priority so existing document forms keep their earlier parsers.
Among the grammars introduced so far, only Q1S has a rule for a sort
declaration. The sorted blocks in this chapter select its parser.
-/

syntax (priority := low) "dsl" "{" (q1sItem ";")* "}" : command

end LogicDsl.Q1S
