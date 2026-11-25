import LogicDsl.Logics.Relational.F0.AbstractSyntax
import Std.Data.HashSet.Lemmas

/-!
# When does an atom hold?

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
What accounts for every answer after an insertion? Consider an arbitrary
atom we want to check. If it is the atom we just inserted, it is present.
Any other atom must already have been in the set to be present now.
Both reasons also suffice. This includes the case where the inserted atom
was already present.

The theorem relates the Boolean check to that logical disjunction. The
standard library's `Std.HashSet.contains_insert` expresses the check as a
Boolean “or”. Simplifying gives two ways for it to be true. The library
compares the inserted atom to the queried one, so the last line uses
symmetry of equality to express the result in the order we stated it.
-/

/-- Inserting one atom makes exactly that atom or an already recorded atom hold. -/
theorem FactSet.holds_insert_iff (facts : FactSet) (inserted queried : GroundAtom) :
    (facts.insert inserted).contains queried = true ↔ queried = inserted ∨ facts.contains queried = true := by
  simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
  exact or_congr eq_comm Iff.rfl

/-!
Return to the [F0 module](../F0.lean) to follow one written atom all the way
from the declaration to the two membership checks.
-/

end LogicDsl.F0
