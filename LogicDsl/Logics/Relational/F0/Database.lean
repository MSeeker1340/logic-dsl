import LogicDsl.Logics.Relational.F0.AbstractSyntax
import Std.Data.HashSet.Lemmas

/-!
# When does an atom hold?

Once an atom has passed the [signature check](./Elaboration.lean), we can ask
whether its tuple belongs to the named relation. Each recorded atom gives
us both the tuple and its relation name. A finite collection of these atoms
therefore suffices for the database. To check membership, compare the whole
atom so that a tuple recorded for one relation counts only for that relation.

A list would be enough to represent a small instance, but checking an
absent fact would visit every recorded atom. We only need to know whether
the whole atom is present. Let's use a *hash set*, which stores each distinct
value once. A hash computed from the atom selects a bucket to search, and
equality distinguishes the atoms in that bucket.
-/

namespace LogicDsl.F0

-- Lean can compute a hash from a structure's fields. For a ground atom those
-- fields are the relation name and the ordered arguments, including each constant's name.
deriving instance Hashable for Constant, GroundAtom

/-- A ground atom holds in this database exactly when the set contains it. -/
abbrev Database := Std.HashSet GroundAtom

/-!
Predict the answers for the employment atom we built earlier. The empty
database contains zero rows. Recording Alice's row makes her atom true,
and recording it again leaves one row. Exchanging the worker and employer
gives a different atom whose row is still absent.
-/

namespace Examples

private def emptyDatabase : Database := {}
private def withEmployment := emptyDatabase.insert employment

#eval emptyDatabase.contains employment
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
Any other atom must already have been in the database to be present now.
Both reasons also suffice. This includes the case where the inserted atom
was already present.

The theorem relates the Boolean check to that logical disjunction. The
standard library's `Std.HashSet.contains_insert` expresses the check as a
Boolean “or”. Simplifying gives two ways for it to be true. The library
compares the inserted atom to the queried one, so the last line uses
symmetry of equality to express the result in the order we stated it.
-/

/-- Inserting one atom makes exactly that atom or an already recorded atom hold. -/
theorem Database.holds_insert_iff (db : Database) (inserted queried : GroundAtom) :
    (db.insert inserted).contains queried = true ↔ queried = inserted ∨ db.contains queried = true := by
  simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
  exact or_congr eq_comm Iff.rfl

/-!
Return to the [F0 module](../F0.lean) to follow one written atom all the way
from the declaration to the two membership checks.
-/

end LogicDsl.F0
