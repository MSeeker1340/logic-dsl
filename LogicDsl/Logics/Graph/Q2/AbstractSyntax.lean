import LogicDsl.Logics.Graph.G1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.Q2

open LogicDsl.G1 (Node)

inductive Term where
  | named (name : String)
  | variable (name : String)
  deriving Repr

structure Pattern where
  subject : Term
  property : Term
  object : Term
  deriving Repr

def Pattern.variables (pattern : Pattern) : List String :=
  [pattern.subject, pattern.property, pattern.object].filterMap fun
    | .named _ => none
    | .variable name => some name

/-- The output labels can select fewer variables than the original pattern binds. -/
structure Query where
  patterns : List Pattern
  labels : List String
  deriving Repr

end LogicDsl.Q2
