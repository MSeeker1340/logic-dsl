import LogicDsl.Logics.Description.O1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O2

/-!
An *assertion* states what holds of particular named individuals.
An inclusion such as {lit}`Person ⊑ ∃ Parent.Person` gives every
person a parent who is a person. A concept assertion such as
{lit}`Person(alice)` lets us apply that inclusion to Alice. A role
assertion such as {lit}`Parent(alice, bob)` states that a particular
ordered pair belongs to the parent relation.

O2 keeps inclusions from O1 and adds both forms of assertion.
A concept assertion keeps the individual name and the concept
expression to test. A role assertion needs the role name and
both individual names in order. In {lit}`Parent(alice, bob)`, Alice
is the child and Bob is the parent. To test either assertion
we must know which elements the names denote.
-/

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
