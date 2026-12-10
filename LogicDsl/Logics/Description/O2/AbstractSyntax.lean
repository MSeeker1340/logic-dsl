import LogicDsl.Logics.Description.O1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O2

/--
An ontology can constrain concepts globally and make assertions about
individuals.
-/
inductive Sentence where
  | inclusion (inclusion : O1.Inclusion)
  | instanceOf (individual : String) (concept : O1.Concept)
  | related (role subject object : String)
  deriving Repr

end LogicDsl.O2
