import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
The document context includes declarations such as `def Person : Sort;`
and `def alice : Person;`. A relation header or existential may supply a
variable's sort. The grammar also admits unannotated binders whose sorts
can be inferred from the formula.
-/

namespace LogicDsl.Q1S

declare_syntax_cat q1sParameter
syntax ident : q1sParameter
syntax ident ":" ident : q1sParameter

declare_syntax_cat q1sBinder
syntax ident : q1sBinder
syntax "(" ident ":" ident ")" : q1sBinder

declare_syntax_cat q1sTerm
syntax ident : q1sTerm

declare_syntax_cat q1sFormula
syntax ident "(" q1sTerm,* ")" : q1sFormula
syntax "(" q1sFormula ")" : q1sFormula
syntax:35 q1sFormula:36 " ∧ " q1sFormula:35 : q1sFormula
syntax "∃ " q1sBinder+ ", " q1sFormula:0 : q1sFormula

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
When another fragment is imported, keep its parser for documents it
already accepts.
-/

syntax (priority := low) "dsl" "{" (q1sItem ";")* "}" : command

end LogicDsl.Q1S
