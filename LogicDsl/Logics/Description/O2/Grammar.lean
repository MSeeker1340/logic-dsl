import LogicDsl.Logics.Description.O1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O2

/-!
An assertion uses application syntax to put individual names
next to the concept or role that constrains them. One name in
parentheses follows a concept expression, as in
`(∃ Parent.Person)(alice)`. Two comma-separated names follow a
role identifier, as in `Parent(alice, bob)`. We keep the O1
inclusion grammar because an O2 ontology can also constrain
concepts throughout its domain. At this point the parser knows
the positions of individual names. The document grammar later
adds a declaration such as `def alice`. Elaboration will check
that each individual in an assertion has already been declared.
-/

declare_syntax_cat o2Sentence
syntax o1Inclusion : o2Sentence
syntax o1Concept "(" ident ")" : o2Sentence
syntax ident "(" ident "," ident ")" : o2Sentence

end LogicDsl.O2
