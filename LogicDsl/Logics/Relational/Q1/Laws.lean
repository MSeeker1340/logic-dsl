import LogicDsl.Logics.Relational.Q1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Rewriting a formula is justified when the new formula gives the same
truth value on every input. Consider extending the scope of an
existential from one side of a conjunction to both sides. The change
makes its witness available to the other side. If that side has no free
occurrence of the bound variable, its truth is independent of the
choice of witness.

For example, compare these two formulas.

```
(∃ org, Works(person, org)) ∧ Located("lab", "nz")
∃ org, Works(person, org) ∧ Located("lab", "nz")
```

In both cases we need a workplace witness and a location fact about
the lab. Changing the value assigned to `org` leaves the location
atom alone. What if that atom were a whole formula? We need a way to
say exactly which values can affect its truth.
-/

namespace LogicDsl.Q1

open LogicDsl.F0 (FactSet)

/-!
The free variables we computed in the first section give us the
independence claim we need. If two assignments agree on every free
variable of a formula, evaluating the formula under either one should
give the same result. We can prove this by induction. An atom uses agreement to read its
arguments. Each part of a conjunction inherits agreement on its own
free variables. Inside an existential, give both assignments the
same witness. The bound name then has the same value even if the
outer assignments disagreed on it. Every other free name of the
body was already free in the enclosing formula.
-/

/-- Agreement on the free variables suffices for equal evaluation. -/
theorem Formula.eval_eq_of_agree (formula : Formula) (facts : FactSet) (domain : List String)
    (first second : Assignment)
    (agree : ∀ name ∈ formula.freeVariables, first name = second name) :
    formula.eval facts domain first = formula.eval facts domain second := by
  induction formula generalizing first second with
  | exists_ name body ih =>
    simp only [Formula.eval]
    apply List.any_congr rfl
    intro value
    apply ih
    intro candidate present
    by_cases bound : candidate = name
    · simp [Assignment.bind, bound]
    · simp only [Assignment.bind, ite_eq_right bound]
      apply agree
      exact List.mem_filter.mpr ⟨present, by simpa using bound⟩
  | conj left right leftIH rightIH =>
    simp only [Formula.eval]
    rw [leftIH first second (fun name present => agree name (List.mem_append_left _ present))]
    rw [rightIH first second (fun name present => agree name (List.mem_append_right _ present))]
  | atom application =>
    simp only [Formula.eval]
    congr 1
    simp only [Formula.freeVariables] at agree
    generalize application.arguments = arguments at agree ⊢
    induction arguments with
    | nil => rfl
    | cons term rest ih =>
      cases term <;> simp_all [Term.value, List.mapM_cons]

/-!
Now move a binder from the left conjunct to cover both sides. Assume
its name has no free occurrence in the right conjunct. It might
occur there under another binder, where the inner binding supplies
the value. Under the assumption, extending the outer assignment
with our witness leaves evaluation of the right conjunct unchanged.

In the forward direction, take a witness from the left conjunct and
use it for the whole body. In the reverse direction, take a witness
from the whole body and reuse it for the left conjunct. In either
direction apply agreement to the right conjunct. If the domain is
empty, neither existential can succeed, so both sides are false.
-/

/-- An existential can extend across a conjunction when it binds
no free occurrence in the other conjunct. -/
theorem Formula.eval_move_exists (left right : Formula) (name : String)
    (fresh : name ∉ right.freeVariables) (facts : FactSet) (domain : List String)
    (assignment : Assignment) :
    (Formula.conj (.exists_ name left) right).eval facts domain assignment =
      (Formula.exists_ name (.conj left right)).eval facts domain assignment := by
  have independent (value : String) :
      right.eval facts domain (assignment.bind name value) = right.eval facts domain assignment := by
    apply right.eval_eq_of_agree
    intro candidate present
    have different : candidate ≠ name := fun equal => fresh (equal ▸ present)
    simp [Assignment.bind, different]
  apply Bool.eq_iff_iff.mpr
  simp only [Formula.eval, Bool.and_eq_true, List.any_eq_true, independent]
  constructor
  · rintro ⟨⟨value, present, leftHolds⟩, rightHolds⟩
    exact ⟨value, present, leftHolds, rightHolds⟩
  · rintro ⟨value, present, leftHolds, rightHolds⟩
    exact ⟨⟨value, present, leftHolds⟩, rightHolds⟩

/-!
To see why the law needs its side condition, let the right conjunct
use `org` freely. Fix the facts and the outer assignment, and change
only the scope of the binder. Suppose Alice works at the lab, the
clinic is the only recorded New Zealand workplace, and the outer
assignment gives `org` the value `"clinic"`.

With the narrow scope, `Works("alice", org)` can use the lab as its
witness, while `Located(org, "nz")` uses the clinic from the outer
assignment. With the wide scope, both atoms use the witness. Neither
workplace passes both tests, so we expect the result to change from
true to false.
-/

namespace Examples

#eval
  let facts : FactSet := ({} : FactSet).insert ⟨"Works", ["alice", "lab"]⟩
  let facts := facts.insert ⟨"Located", ["clinic", "nz"]⟩
  let domain := activeDomain facts
  let assignment := Assignment.empty.bind "org" "clinic"
  let employment : Formula := .atom ⟨"Works", [.constant "alice", .variable "org"]⟩
  let location : Formula := .atom ⟨"Located", [.variable "org", .constant "nz"]⟩
  let narrow : Formula := .conj (.exists_ "org" employment) location
  let wide : Formula := .exists_ "org" (.conj employment location)
  (narrow.eval facts domain assignment, wide.eval facts domain assignment)
-- Expect (true, false)

end Examples

/-!
The law gives us a step toward writing queries with their existential
binders up front. Before moving a binder, inspect the free variables
of the conjunct it would enclose. In the counterexample, moving the
binder captures the free `org` in the location atom. That changes
which workplace the atom tests.

Q1 lets every variable take any object in the active domain. Consider
`Works(value, org) ∧ Located(org, value)`. Using one variable here asks
for a person and a country with the same value. Can a relation
signature tell us that these positions require different kinds of
objects? That question leads to many-sorted signatures.
-/

end LogicDsl.Q1
