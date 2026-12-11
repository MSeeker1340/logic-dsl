set_option doc.verso true

namespace LogicDsl.O1

/-!
A *concept* describes which elements of a domain belong to a class.
A *role* is a binary relation that can connect an element to others.
With these two kinds of vocabulary we can describe a class by what
its members are connected to. For example, the employed elements
are those that have a {lit}`Works` edge to an element in
{lit}`Organization`.

A *role restriction* forms a concept from a role and a target
concept, called its *filler*. We write {lit}`∃ Works.Organization` for
the concept that requires at least one such edge. We write
{lit}`∀ Works.Organization` for the concept that requires every
{lit}`Works` edge to lead to an organization. Each restriction
therefore needs the role name and a concept expression for its
filler. That expression can itself contain a restriction.

We can also combine concepts at the current element with negation,
conjunction, and disjunction. The concept {lit}`⊤` contains every
element and {lit}`⊥` contains none. These are the expressions of O1,
our terminology language for the description logic ALC.
-/

/--
A concept describes a subset of the domain. A role name labels a binary
relation.
-/
inductive Concept where
  | named (name : String)
  | top
  | bottom
  | neg (body : Concept)
  | conj (left right : Concept)
  | disj (left right : Concept)
  | some (role : String) (filler : Concept)
  | all (role : String) (filler : Concept)
  deriving Repr, BEq

/-!
A *concept inclusion* says that membership in one concept implies
membership in another throughout the domain. For example,
{lit}`LabStaff ⊑ ∃ Works.Organization` requires each member of the lab
staff to have a workplace that is an organization. The tree keeps
both sides as expressions. To say when the inclusion holds, we
need to interpret those expressions on a common domain.
-/

/--
Every member of the sub-concept must also belong to the super-concept.
-/
structure Inclusion where
  sub : Concept
  sup : Concept
  deriving Repr

end LogicDsl.O1
