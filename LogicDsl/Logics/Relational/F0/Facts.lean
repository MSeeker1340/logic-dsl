import LogicDsl.Logics.Relational.F0.AbstractSyntax
import Std.Data.HashSet.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A signature tells us which atoms we can form. Declaring `Works(person, org)`
allows us to ask whether Alice works at the lab. What gives that question
a truth value? A binary relation is a set of ordered pairs.
We need to say which set the name `Works` denotes.

In F0, the constant names themselves are our objects. Each declared
relation starts with an empty set. Asserting `Works("alice", "lab")` adds the pair
`("alice", "lab")` to the set denoted by `Works`. Checking the same atom asks
whether that pair belongs to the set at this point. The same pair can belong
to another relation independently.

How can we represent all those sets in Lean? Each asserted ground atom
already carries both a relation name and its tuple of constants. A
single set of these atoms gives an *interpretation* of each declared
relation name, meaning the set of tuples it denotes. Its tuples are exactly
the argument lists of the stored atoms bearing its name.

A list would be enough to hold the asserted atoms, but checking an
absent fact would visit every recorded atom. We only need to know whether
the whole atom is present. A *hash set* supports that lookup and stores
each distinct value once. A hash computed from the atom selects a bucket to search, and
equality distinguishes the atoms in that bucket.
-/

namespace LogicDsl.F0

-- Lean can compute a hash from a structure's fields. For a ground atom those
-- fields are the relation name and the ordered object names.
deriving instance Hashable for GroundAtom

/-- A ground atom holds here exactly when the set contains it. -/
abbrev FactSet := Std.HashSet GroundAtom

/-!
Before any assertion, Alice's pair is absent from `Works`. What
happens when we assert her atom twice? How many distinct facts will we
have, and will exchanging the two arguments still give us a true claim?
-/

namespace Examples

private def emptyFacts : FactSet := {}
private def withEmployment := emptyFacts.insert employment

#eval emptyFacts.contains employment
-- false

#eval withEmployment.contains employment
-- true

#eval (withEmployment.insert employment).size
-- 1

#eval withEmployment.contains reversedEmployment
-- false

end Examples

/-!
Inserting Alice’s atom twice leaves the set with one member. The reversed
atom also fits the signature, but its ordered arguments differ from those
of the stored atom, so the membership test returns `false`.

# Reading back a relation

Membership answers a question about one specified tuple. To read back an
entire relation, we can use just its name. The argument lists of the
atoms with that name are the relation's tuples.
-/

def FactSet.tuples (facts : FactSet) (relation : String) : List (List String) :=
  let matchingAtoms := facts.toList.filter fun atom => atom.relation == relation
  matchingAtoms.map GroundAtom.arguments

/-!
In this example Alice works at the lab, Ben works at the clinic, and
Zoe visits the lab. The example assumes declarations for `Works` and
`Visits`. Here we build
the Lean atoms directly to examine the fact set. In a written program the
elaborator checks each atom against its declaration. Which tuples belong to `Works`? We expect Alice's and Ben's
pairs. Zoe's atom contributes its pair to `Visits`. The constants
retain their positions inside each tuple. The tuples themselves may
be enumerated in either order.
-/

namespace Examples

#eval
  let benWorks : GroundAtom := ⟨worksSignature.name, ["ben", "clinic"]⟩
  let zoeVisits : GroundAtom := ⟨"Visits", ["zoe", "lab"]⟩
  let facts : FactSet := (withEmployment.insert benWorks).insert zoeVisits
  facts.tuples worksSignature.name
-- [["alice", "lab"], ["ben", "clinic"]]

end Examples

/-!
We can now check an atom against the facts. How can we combine
declaration, assertion, and checking in one F0 program?
-/

end LogicDsl.F0
