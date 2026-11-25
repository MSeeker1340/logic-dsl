import LogicDsl.Logics.Relational.F0.AbstractSyntax
import Std.Data.HashSet.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A signature tells us which atoms we can form. Declaring `Works(person, org)`
allows us to ask whether Alice works at the lab. What gives that question
a truth value? Recall that a binary relation is a set of ordered pairs.
We need to say which set the name `Works` denotes.

Let's take the constant names themselves as our objects. Start each declared
relation with the empty set. Asserting `Works("alice", "lab")` adds the pair
`("alice", "lab")` to the set denoted by `Works`. Checking the same atom asks
whether that pair belongs to the set at this point. The same pair can belong
to another relation independently.

How can we represent all those sets in Lean? Each asserted ground atom
already carries both a relation name and its tuple of constants. Keep a
single set of these atoms. This gives an *interpretation* of each declared
relation name, meaning the set of tuples it denotes. Its tuples are exactly
the argument lists of the stored atoms bearing its name.

A list would be enough to hold the asserted atoms, but checking an
absent fact would visit every recorded atom. We only need to know whether
the whole atom is present. Let's use a *hash set*, which stores each distinct
value once. A hash computed from the atom selects a bucket to search, and
equality distinguishes the atoms in that bucket.
-/

namespace LogicDsl.F0

-- Lean can compute a hash from a structure's fields. For a ground atom those
-- fields are the relation name and the ordered arguments, including each constant's name.
deriving instance Hashable for Constant, GroundAtom

/-- A ground atom holds here exactly when the set contains it. -/
abbrev FactSet := Std.HashSet GroundAtom

/-!
Before any assertion, Alice's pair is absent from `Works`. Predict what
happens when we assert her atom twice. How many distinct facts will we
have, and will exchanging the two arguments still give us a true claim?
-/

namespace Examples

private def emptyFacts : FactSet := {}
private def withEmployment := emptyFacts.insert employment

#eval emptyFacts.contains employment
-- Expected output: false

#eval withEmployment.contains employment
-- Expected output: true

#eval (withEmployment.insert employment).size
-- Expected output: 1

#eval withEmployment.contains reversedEmployment
-- Expected output: false

end Examples

/-!
Membership answers a question about one specified tuple. To read back an
entire relation, we can use just its name. Keep the atoms with that name
and take their argument lists.
-/

def FactSet.tuples (facts : FactSet) (relation : String) : List (List Constant) :=
  let matchingAtoms := facts.toList.filter fun atom => atom.relation == relation
  matchingAtoms.map GroundAtom.arguments

/-!
Suppose Alice works at the lab, Ben works at the clinic, and Zoe visits
the lab. Assume `Works` and `Visits` have both been declared. Here we build
the Lean atoms directly to examine the fact set. In a written program the
elaborator checks each atom against its declaration. Which tuples belong to `Works`? We expect Alice's and Ben's
pairs. Zoe's atom contributes its pair to `Visits`. Look at the constants
inside each resulting tuple. Their positions matter, while the set of
tuples may be enumerated in either order.
-/

namespace Examples

#eval
  let benWorks : GroundAtom := ⟨worksSignature.name, [⟨"ben"⟩, ⟨"clinic"⟩]⟩
  let zoeVisits : GroundAtom := ⟨"Visits", [⟨"zoe"⟩, ⟨"lab"⟩]⟩
  let facts : FactSet := (withEmployment.insert benWorks).insert zoeVisits
  facts.tuples worksSignature.name
-- Expected tuples (in either order):
-- [[{ name := "ben" }, { name := "clinic" }], [{ name := "alice" }, { name := "lab" }]]

end Examples

/-!
We can now check an atom against the facts. Continue with
writing a complete F0 program to put declaration, assertion,
and checking together.
-/

end LogicDsl.F0
