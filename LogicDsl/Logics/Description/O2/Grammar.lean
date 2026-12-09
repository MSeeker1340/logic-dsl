import LogicDsl.Logics.Description.O1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O2

declare_syntax_cat o2Sentence
syntax o1Inclusion : o2Sentence
syntax o1Concept "(" ident ")" : o2Sentence
syntax ident "(" ident "," ident ")" : o2Sentence

end LogicDsl.O2
