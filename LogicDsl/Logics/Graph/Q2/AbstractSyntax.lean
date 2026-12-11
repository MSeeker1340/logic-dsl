import LogicDsl.Logics.Graph.G1.AbstractSyntax

set_option doc.verso true

/-!
A *graph pattern* is a triple with slots that can contain variables.
To find people who work at an organization in New Zealand, we use an
employment pattern and a location pattern. Both use the same variable
for the organization, so a match has to connect the two edges at
the same node. A variable can also stand for the property.

A quoted term matches a named value. A variable can match either kind
of endpoint and can take a named property as its value. The pattern
keeps all three slots so it can express these choices independently.
-/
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

/-!
A *projection* chooses which values to report from each full match.
If we only want the person, we can hide the organization in the
answer. The organization still has to satisfy both patterns. In a
pattern definition, the header both binds the variables and gives
their initial output order. Keeping the patterns and output labels
separate lets us change the latter by projection.
-/
/--
The output labels can select fewer variables than the original pattern
binds.
-/
structure Query where
  patterns : List Pattern
  labels : List String
  deriving Repr

/-!
The representation keeps the constraints and the output selection.
The grammar now needs a way to write both.
-/
end LogicDsl.Q2
