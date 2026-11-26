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

A successful existential test can stop as soon as it finds a witness.
To return false, the evaluator needs to know when it has exhausted the
possibilities. The recorded facts give us a finite collection of names
to try. We take those names as the *active domain* of a request.

For the staffing example those names are `"alice"`, `"lab"`, `"ben"`,
`"clinic"`, and `"nz"`. With `person` set to `"ben"`, just one choice
for `org` passes the employment test, namely `"clinic"`. That choice
fails the location test. We have accounted for every candidate, so
the existential is false for Ben.

A literal still denotes its own value.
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
order and returns `none` if any value is missing. The document supplies every free variable's value.
Returning `false` for an incomplete assignment also gives the Lean
function a result when called directly.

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
Section 2.1 instantiated a formula by putting a constant wherever a
variable occurs free. We can get the same result by carrying the value
in an assignment until an atom needs it. At a quantifier with the same name, its
witness takes precedence. At a quantifier with a different name, the
two bindings affect different lookups.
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
A relation defined by a formula answers a request with the values
that make its body hold. The signature supplies the variable names
in the order we need to report their values. A search over those
names can bind the first name to each candidate in turn and recurse
on the rest.

Once every name has a value, all that remains is the test of the
body. A successful test contributes one empty suffix. Each recursive
caller prepends its chosen value as the answer returns. A failed
test contributes no answer. The same base case explains why a
definition with an empty header can have one answer.

Every complete output tuple is tried once because the domain has
distinct values. For each tuple the body answers a yes-or-no question.
Two witnesses for an existential can both justify the same answer.
-/

/-- The satisfying output tuples in header order, before sorting for display. -/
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
If Alice works at both the lab and the clinic and both are in New
Zealand, either workplace makes the conjunction hold. How many
answers does this give when the only output is `person`?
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
insertion can also supply a witness that was missing earlier. A relation
may therefore acquire answers after its definition. Which facts should
the document runner pass to the evaluator at each request?
-/

end LogicDsl.Q1
