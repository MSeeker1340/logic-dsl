import LogicDsl.Logics.Relational.F0.Facts
import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import Std.Data.HashSet.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Does Alice work for an organization in New Zealand? The `dsl`
elaborator needs to answer using the facts visible at the request.
Here are two facts it could have recorded.

```
Works("alice", "lab")
Located("lab", "nz")
```

The formula to test is `∃ org, Works("alice", org) ∧ Located(org, "nz")`.
Both atoms hold when `org` is `"lab"`, so the existential is true.
The elaborator can use this same test while trying values for a query's
free variables.

In F0, object names themselves are the objects. Any string we could
write as a constant is a possible object. A ground check supplies all
its arguments, so it can test the fact directly without ranging over
those names.

With `∃ org`, we need a range for witnesses. An open range would
include every possible object name, even ones that never appear in
the document. For Q1 we close the search over the *active domain*,
the finite set of names in the recorded facts. In this example those
names are `"alice"`, `"lab"`, and `"nz"`. A literal such as `"au"` can
still name an object in a formula. It becomes a candidate for `org`
only if it occurs in a recorded fact.
-/

namespace LogicDsl.Q1

open LogicDsl.F0 (FactSet GroundAtom)

/-- Each constant occurring in a recorded tuple, once. -/
def activeDomain (facts : FactSet) : List String :=
  (facts.toList.flatMap GroundAtom.arguments).eraseDups

/-!
Once we choose a candidate, every occurrence bound by the same binder
must use it. An *assignment* keeps track of the current choice for
each variable name. A function returning an option gives us a direct
representation. Binding a variable produces a new function that
returns the witness at that name and delegates all other lookups to
the old assignment. Passing the new assignment only to the body gives
the inner binding precedence there.
-/

/-- The values currently supplied for variable names. -/
abbrev Assignment := String → Option String

def Assignment.empty : Assignment := fun _ => none

/-- The assignment with a new value for one name and the previous values for all others. -/
def Assignment.bind (assignment : Assignment) (name : String) (value : String) : Assignment :=
  fun candidate => if candidate = name then some value else assignment candidate

/-!
The result of evaluating a term is an object name, ready to use as
an argument in an F0 ground atom. A literal supplies that name
directly. A variable gets it from the assignment.
-/

/-- The value of a term under an assignment. -/
def Term.value (assignment : Assignment) : Term → Option String
  | .constant name => some name
  | .variable name => assignment name

/-!
Once the terms have values, evaluating an atom reduces to the ground
check from Chapter 1. The ground atom keeps the same relation name.
Its arguments come from `mapM`, which reads the term values in
order and returns `none` if any value is missing. With an incomplete
assignment we may be unable to form a ground atom. The evaluator
returns `false` in that case.

Conjunction tests both formulas with the same assignment. For an
existential, `List.any` tries each candidate with its extended
assignment and stops at the first success. Every recursive call uses
the same domain, so we can compute it once per request and pass it
through the recursion.
-/

/-- The truth value of a formula for the given facts, domain, and assignment. -/
def Formula.eval (facts : FactSet) (domain : List String) : Formula → Assignment → Bool
  | .atom a, assignment =>
    match a.arguments.mapM (Term.value assignment) with
    | some values => facts.contains ⟨a.relation, values⟩
    | none => false
  | .conj left right, assignment =>
    left.eval facts domain assignment && right.eval facts domain assignment
  | .exists name body, assignment =>
    domain.any fun value => body.eval facts domain (assignment.bind name value)

/-!
In `Works("alice", org) ∧ Located(org, "nz")`, assigning `"lab"` to
`org` has the same effect as substituting `"lab"` into both atoms.
The theorem below extends that observation to formulas with binders.
A quantifier for the same name supplies its own witness. With two
different names, the bindings affect different lookups.
-/

/-- Substituting a constant has the same effect as assigning its value. -/
theorem Formula.eval_substituteConstant (formula : Formula) (name value : String)
    (facts : FactSet) (domain : List String) (assignment : Assignment) :
    (formula.substituteConstant name value).eval facts domain assignment =
      formula.eval facts domain (assignment.bind name value) := by
  induction formula generalizing assignment with
  | «exists» binder body ih =>
    simp only [Formula.substituteConstant, Formula.eval]
    apply List.any_congr rfl
    intro witness
    by_cases same : binder = name
    · simp only [same, ite_true]
      congr 1
      funext candidate
      by_cases bound : candidate = name <;> simp [Assignment.bind, bound]
    · rw [ite_eq_right same, ih]
      congr 1
      funext candidate
      by_cases bound : candidate = name
      · simp [Assignment.bind, bound, Ne.symm same]
      · simp [Assignment.bind, bound]
  | atom a =>
    simp only [Formula.substituteConstant, Formula.eval, List.mapM_map]
    congr 2
    funext term
    cases term with
    | constant => rfl
    | «variable» original =>
      by_cases bound : original = name <;>
        simp [Term.substituteConstant, Term.value, Assignment.bind, bound]
  | conj left right leftIH rightIH =>
    simp only [Formula.substituteConstant, Formula.eval, leftIH, rightIH]

/-- The truth value of a closed formula over the active domain of the recorded facts. -/
def Formula.holds (formula : Formula) (facts : FactSet) : Bool :=
  formula.eval facts (activeDomain facts) Assignment.empty

/-!
The earlier test fixed Alice's name. If we put `person` in that
position, we can ask which people qualify under
`∃ org, Works(person, org) ∧ Located(org, "nz")`. We try each candidate
for `person` and keep the ones that make the formula hold. With several free variables,
we also need an order for reporting their values. The evaluator can
take an ordered list of names, bind the first to each candidate in
turn, and recurse on the rest.

Once every name has a value, all that remains is the test of the
body. A successful test contributes one empty suffix. Each recursive
caller prepends its chosen value as the answer returns. A failed
test contributes no answer. With an empty list of names, this base
case gives one empty answer exactly when the formula holds.

Every complete output tuple is tried once because the domain has
distinct values. For each tuple the body answers a yes-or-no question.
Two witnesses for an existential can both justify the same answer.
-/

/-- The satisfying tuples in the order of the requested variable names. -/
def Formula.answers (body : Formula) (outputs : List String) (facts : FactSet) :
    List (List String) :=
  let domain := activeDomain facts
  let rec collect (outputs : List String) (assignment : Assignment) : List (List String) :=
    match outputs with
    | [] => if body.eval facts domain assignment then [[]] else []
    | name :: remaining =>
      domain.flatMap fun value =>
        (collect remaining (assignment.bind name value)).map (value :: ·)
  collect outputs Assignment.empty

namespace Examples

/-!
The Lean example uses `staffBody` for the formula with `person` free.
If Alice works at both the lab and the clinic and both are in New
Zealand, either workplace makes the conjunction hold. How many answers
does this give when the only output is `person`?
-/

#eval
  let facts : FactSet := {}
  let facts := facts.insert ⟨"Works", ["alice", "lab"]⟩
  let facts := facts.insert ⟨"Works", ["alice", "clinic"]⟩
  let facts := facts.insert ⟨"Located", ["lab", "nz"]⟩
  let facts := facts.insert ⟨"Located", ["clinic", "nz"]⟩
  staffBody.answers ["person"] facts
-- [["alice"]]

end Examples

/-!
# What can more facts change?

A document can acquire facts between two requests. Could an insertion
invalidate a formula that already holds? An atom keeps its supporting
ground fact. Each side of a
conjunction keeps its justification. An existential keeps its old
witness as long as the domain still contains it.

These three reasons give us an induction on the formula. In the
existential case the old witness extends the assignment, so the
induction hypothesis must hold for arbitrary assignments. The first
lemma assumes that both the facts and the domain grow. The document
case will follow because adding facts can only add candidates to
the active domain.

In the proof, `List.any_eq_true` exposes a witness and its membership
in the domain. Similarly, `Std.HashSet.contains_iff_mem` exposes the
membership of a ground atom. These let us use the two inclusion
hypotheses directly.
-/

/-- Enlarging the facts and witness domain preserves evaluation to true. -/
theorem Formula.eval_mono (formula : Formula) {before after : FactSet}
    {oldDomain newDomain : List String}
    (factsIncluded : ∀ {fact : GroundAtom}, fact ∈ before → fact ∈ after)
    (domainIncluded : ∀ {value : String}, value ∈ oldDomain → value ∈ newDomain)
    (assignment : Assignment) (holds : formula.eval before oldDomain assignment = true) :
    formula.eval after newDomain assignment = true := by
  induction formula generalizing assignment with
  | «exists» name body ih =>
    simp only [Formula.eval, List.any_eq_true] at holds ⊢
    obtain ⟨value, present, bodyHolds⟩ := holds
    exact ⟨value, domainIncluded present, ih _ bodyHolds⟩
  | conj left right leftIH rightIH =>
    simp only [Formula.eval, Bool.and_eq_true] at holds ⊢
    exact ⟨leftIH _ holds.1, rightIH _ holds.2⟩
  | atom a =>
    cases values : a.arguments.mapM (Term.value assignment) with
    | none => simp [Formula.eval, values] at holds
    | some arguments =>
      simp only [Formula.eval, values, Std.HashSet.contains_iff_mem] at holds ⊢
      exact factsIncluded holds

/-!
When the domain comes from the facts, why does the inclusion required
by the theorem follow? Each old candidate occurs as an argument of some
recorded atom. That atom is still present after an insertion, so its
arguments are still candidates.
-/

/-- A closed formula that holds still holds after enlarging the recorded facts. -/
theorem Formula.holds_mono (formula : Formula) {before after : FactSet}
    (included : ∀ {fact : GroundAtom}, fact ∈ before → fact ∈ after)
    (holds : formula.holds before = true) : formula.holds after = true := by
  apply formula.eval_mono included _ Assignment.empty holds
  intro value present
  simp only [activeDomain, List.mem_eraseDups, List.mem_flatMap, Std.HashSet.mem_toList] at present ⊢
  obtain ⟨fact, recorded, argument⟩ := present
  exact ⟨fact, included recorded, argument⟩

/-!
A formula that holds can keep its old witness as we record more facts.
An insertion can also supply a witness that was missing earlier. How
can we ask again who works for a New Zealand organization as the facts change?
-/

end LogicDsl.Q1
