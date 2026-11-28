import LogicDsl.Logics.Relational.Q1.Evaluation
import Std.Data.ExtHashMap.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Moving a binder changes which parts of a formula can see its witness.
When can that change leave the truth value alone? In the two formulas
below, the binder for `org` first covers the employment atom and then
both atoms.

```
(∃ org, Works(person, org)) ∧ Located("lab", "nz")
∃ org, Works(person, org) ∧ Located("lab", "nz")
```

In both cases we need a workplace witness and a location fact about
the lab. Changing the value assigned to `org` leaves the location
atom alone.
-/

namespace LogicDsl.Q1

open LogicDsl.F0 (FactSet)

/-!
A formula rewrite should preserve truth however we supply the facts,
the domain of possible witnesses, and the assignment of free variables.
Two formulas are equivalent if they give the same result for every
choice of these inputs, using the same inputs for both formulas.
-/

/-- Two formulas are equivalent when they have the same truth value
for every choice of facts, domain, and assignment. -/
def Formula.Equivalent (first second : Formula) : Prop :=
  ∀ (facts : FactSet) (domain : List String) (assignment : Assignment),
    first.eval facts domain assignment = second.eval facts domain assignment

/-!
To prove the scope law, we need to show that binding the witness
leaves the right conjunct's truth value alone. By the following
lemma, it suffices to check that the two assignments agree on each
of the conjunct's free variables.

The proof works by induction on the formula. An atom uses
agreement to read its arguments. Each part of a conjunction inherits
agreement on its own free variables. For an existential, we compare
the two evaluations one witness at a time. Using the same witness on
both sides makes the bound name agree even if the outer assignments
disagreed. Every other free name of the body was already free in the
enclosing formula.
-/

/-- Agreement on the free variables suffices for equal evaluation. -/
private theorem Formula.eval_eq_of_agree (formula : Formula) (facts : FactSet) (domain : List String)
    (first second : Assignment)
    (agree : ∀ name ∈ formula.freeVariables, first[name]? = second[name]?) :
    formula.eval facts domain first = formula.eval facts domain second := by
  -- temporary: `generalizing` reverts both assignments before induction.
  -- Each induction hypothesis then quantifies over both, so the existential
  -- case can instantiate it with the assignments extended by a witness.
  -- Lean also reverts and reintroduces the dependent `agree` hypothesis
  -- while keeping `facts` and `domain` fixed.
  induction formula generalizing first second with
  | «exists» name body ih =>
    -- temporary: Use the same candidate witness on both sides and show that
    -- the updated assignments agree on every free name in the body.
    simp only [Formula.eval]
    apply List.any_congr rfl
    intro value
    apply ih
    intro candidate present
    by_cases bound : candidate = name
    · subst candidate
      simp
    · simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, ite_eq_right (Ne.symm bound)]
      apply agree
      exact List.mem_filter.mpr ⟨present, by simpa using bound⟩
  | conj left right leftIH rightIH =>
    -- temporary: Restrict agreement to each conjunct's free names, then
    -- apply the corresponding induction hypothesis to each side.
    simp only [Formula.eval]
    rw [leftIH first second (fun name present => agree name (List.mem_append_left _ present))]
    rw [rightIH first second (fun name present => agree name (List.mem_append_right _ present))]
  | atom a =>
    -- temporary: The relation and facts are fixed, so it suffices to show
    -- that the argument list evaluates to the same optional tuple.
    simp only [Formula.eval]
    congr 1
    simp only [Formula.freeVariables] at agree
    generalize a.arguments = arguments at agree ⊢
    -- temporary: Compare one term at a time. Constants supply their own
    -- values, and agreement gives equal lookups for variables.
    induction arguments with
    | nil => rfl
    | cons term rest ih =>
      cases term <;> simp_all [Term.value, List.mapM_cons]

/-!
If the bound name has no free occurrence in the right conjunct,
the new binding leaves all its free variables unchanged. The name
can still occur there under another binder.

A witness for the left conjunct then works for the combined body,
and a witness for the combined body still works for the left
conjunct. Agreement preserves the right conjunct in both directions.
If the domain is empty, both formulas are false because neither
existential has a witness.
-/

/-- An existential can extend across a conjunction when it binds
no free occurrence in the other conjunct. -/
theorem Formula.move_exists (left right : Formula) (name : String)
    (fresh : name ∉ right.freeVariables) :
    Formula.Equivalent (.conj (.exists name left) right) (.exists name (.conj left right)) := by
  intro facts domain assignment
  have independent (value : String) :
      right.eval facts domain (assignment.insert name value) = right.eval facts domain assignment := by
    apply right.eval_eq_of_agree
    intro candidate present
    have different : candidate ≠ name := fun equal => fresh (equal ▸ present)
    simp [Std.ExtHashMap.getElem?_insert, Ne.symm different]
  apply Bool.eq_iff_iff.mpr
  simp only [Formula.eval, Bool.and_eq_true, List.any_eq_true, independent]
  constructor
  · rintro ⟨⟨value, present, leftHolds⟩, rightHolds⟩
    exact ⟨value, present, leftHolds, rightHolds⟩
  · rintro ⟨value, present, leftHolds, rightHolds⟩
    exact ⟨⟨value, present, leftHolds⟩, rightHolds⟩

/-!
What changes if `org` occurs free in the right conjunct? We can
isolate the effect of scope by using the same facts and assignment
for both formulas. Alice works at the lab, the clinic is the only
recorded New Zealand workplace, and the outer assignment gives
`org` the value `"clinic"`.

With the narrow scope, `Works("alice", org)` can use the lab as its
witness, while `Located(org, "nz")` uses the clinic from the outer
assignment. With the wide scope, both atoms use the witness. Neither
workplace passes both tests, so we expect the result to change from
true to false. One such evaluation suffices to show that these two
formulas are inequivalent.
-/

namespace Examples

#eval
  let facts : FactSet := ({} : FactSet).insert ⟨"Works", ["alice", "lab"]⟩
  let facts := facts.insert ⟨"Located", ["clinic", "nz"]⟩
  let domain := activeDomain facts
  let assignment := Assignment.empty.insert "org" "clinic"
  let employment : Formula := .atom ⟨"Works", [.constant "alice", .variable "org"]⟩
  let location : Formula := .atom ⟨"Located", [.variable "org", .constant "nz"]⟩
  let narrow : Formula := .conj (.exists "org" employment) location
  let wide : Formula := .exists "org" (.conj employment location)
  (narrow.eval facts domain assignment, wide.eval facts domain assignment)
-- (true, false)

end Examples

/-!
The law gives us a step toward writing queries with their existential
binders up front. Its free-variable condition guards against the
capture we saw in the counterexample. Moving the binder captures
the free `org` in the location atom and changes which workplace it tests.

Q1 lets every variable take any object in the active domain. In
`Works(value, org) ∧ Located(org, value)`, using one variable asks
for a person and a country with the same value. Can a relation
signature tell us that these positions require different kinds of
objects? That question leads to many-sorted signatures.
-/

end LogicDsl.Q1
