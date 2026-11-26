import LogicDsl.Logics.Relational.F0.Facts
import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import Std.Data.HashSet.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Elaboration establishes where the names in a formula come from.
Evaluation asks whether the formula holds for particular values of its
free variables and a particular set of facts. For an existential we
must find a value that makes its body hold.

Try this with the staffing formula. Give `person` the value `"alice"`
and try `"lab"` for `org`. The
employment atom becomes `Works("alice", "lab")` and the location atom
becomes `Located("lab", "nz")`. With these two facts, the formula holds
for Alice. Ben works at the clinic. Trying `"clinic"` supplies the
employment fact for Ben, but that choice also requires a location fact
for the clinic. Trying `"lab"` would give the required location and
fail the employment test.

To turn this hand calculation into a finite search, Q1 takes the
values to try from the *active domain*, the objects that
occur in the recorded tuples. A literal still denotes its own value.
If a document mentions an object only in a formula, that mention
supplies no new candidate for a variable. Zero-argument facts can hold
even with an empty active domain. A binder over that domain has no
witness.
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

/-- Give a name a value inside a scope, preserving the other values. -/
def Assignment.bind (assignment : Assignment) (name : String) (value : String) : Assignment :=
  fun candidate => if candidate = name then some value else assignment candidate

/-!
The result of evaluating a term is an object name, ready to use as
an argument in an F0 ground atom. A literal supplies that name
directly. A variable gets it from the assignment.
-/

/-- Read a term's value under an assignment. -/
def Term.value (assignment : Assignment) : Term → Option String
  | .constant name => some name
  | .variable name => assignment name

/-!
Once the terms have values, evaluating an atom reduces to the ground
check from Chapter 1. Keep the relation name and use `mapM` to read
the argument values in order. In `Option`, this
gives one tuple if all the arguments have values and `none` if any
value is missing. The document supplies every free variable's value.
Returning `false` for an incomplete assignment also gives the Lean
function a result when called directly.

Conjunction tests both formulas with the same assignment. For an
existential, `List.any` tries each candidate with its extended
assignment and stops at the first success. Pass the domain into this
recursion so we can compute it once for all tests at a request.
-/

/-- Evaluate a formula against recorded facts using the supplied domain and assignment. -/
def Formula.eval (facts : FactSet) (domain : List String) : Formula → Assignment → Bool
  | .atom application, assignment =>
    match application.arguments.mapM (Term.value assignment) with
    | some values => facts.contains ⟨application.relation, values⟩
    | none => false
  | .conj left right, assignment =>
    left.eval facts domain assignment && right.eval facts domain assignment
  | .exists_ name body, assignment =>
    domain.any fun value => body.eval facts domain (assignment.bind name value)

/-- Check a closed formula over the active domain of the recorded facts. -/
def Formula.holds (formula : Formula) (facts : FactSet) : Bool :=
  formula.eval facts (activeDomain facts) Assignment.empty

/-!
A view also needs to choose values for the names in its output header.
For each choice of the first value, choose the remaining values with
that binding in scope. When there are no more names to fill, evaluate
the body. A successful test contributes the empty suffix, which lets
the caller prepend the values it chose. A failed test contributes no
row. This also explains why a view with an empty header can have one
answer.

Every complete output tuple is tried once because the domain has
distinct values. For each tuple the body answers a yes-or-no question.
Two witnesses for an existential can both justify the same row.
-/

/-- The satisfying output tuples in header order, before sorting for display. -/
def View.answers (view : View) (facts : FactSet) : List (List String) :=
  let domain := activeDomain facts
  let rec rows (outputs : List String) (assignment : Assignment) : List (List String) :=
    match outputs with
    | [] => if view.body.eval facts domain assignment then [[]] else []
    | name :: remaining =>
      domain.flatMap fun value =>
        (rows remaining (assignment.bind name value)).map (value :: ·)
  rows view.outputs Assignment.empty

namespace Examples

/-!
Suppose Alice now works at both the lab and the clinic, and both places
are recorded in New Zealand. Under each witness the conjunction is
true. Predict the number of rows for the view that reports only people.
-/

#eval
  let facts : FactSet := {}
  let facts := facts.insert ⟨"Works", ["alice", "lab"]⟩
  let facts := facts.insert ⟨"Works", ["alice", "clinic"]⟩
  let facts := facts.insert ⟨"Located", ["lab", "nz"]⟩
  let facts := facts.insert ⟨"Located", ["clinic", "nz"]⟩
  let view : View := ⟨["person"], staffBody⟩
  view.answers facts
-- Expect [["alice"]]

end Examples

/-!
# What can more facts change?

A document can acquire facts between two requests. Could an insertion
invalidate a formula that already holds? An atom keeps its supporting
ground fact. Each side of a
conjunction keeps its justification. An existential keeps its old
witness as long as the domain still contains it.

We can state these reasons together as an induction on the formula.
Keep the assignment arbitrary in the induction so that the
existential case can use the hypothesis with a binding for its old
witness. First prove preservation when both the facts and the domain
grow. Then explain why growing the fact set grows its active domain.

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
  | exists_ name body ih =>
    simp only [Formula.eval, List.any_eq_true] at holds ⊢
    obtain ⟨value, present, bodyHolds⟩ := holds
    exact ⟨value, domainIncluded present, ih _ bodyHolds⟩
  | conj left right leftIH rightIH =>
    simp only [Formula.eval, Bool.and_eq_true] at holds ⊢
    exact ⟨leftIH _ holds.1, rightIH _ holds.2⟩
  | atom application =>
    cases values : application.arguments.mapM (Term.value assignment) with
    | none => simp [Formula.eval, values] at holds
    | some arguments =>
      simp only [Formula.eval, values, Std.HashSet.contains_iff_mem] at holds ⊢
      exact factsIncluded holds

/-!
For a document check, the evaluator takes its domain from the facts.
Why does the domain inclusion required by the theorem follow? Each old
candidate occurs as an argument of some recorded atom. That atom is
still present after an insertion, so its arguments are still candidates.
-/

/-- Enlarging the recorded facts preserves a successful closed check. -/
theorem Formula.holds_mono (formula : Formula) {before after : FactSet}
    (included : ∀ {fact : GroundAtom}, fact ∈ before → fact ∈ after)
    (holds : formula.holds before = true) : formula.holds after = true := by
  apply formula.eval_mono included _ Assignment.empty holds
  intro value present
  simp only [activeDomain, List.mem_eraseDups, List.mem_flatMap, Std.HashSet.mem_toList] at present ⊢
  obtain ⟨fact, recorded, argument⟩ := present
  exact ⟨fact, included recorded, argument⟩

/-!
A successful check stays true as the document acquires facts. An
insertion can also supply a witness that was missing earlier. A view
defined once may therefore acquire answers later. Which facts should
the document runner pass to the evaluator at each request?
-/

end LogicDsl.Q1
