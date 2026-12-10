import LogicDsl.Logics.Description.O1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O1
universe u

/-- An interpretation chooses a subset for each concept name and a
relation for each role name on a nonempty domain. -/
structure Interpretation (Domain : Type u) where
  nonempty : Nonempty Domain
  concept : String → Domain → Prop
  role : String → Domain → Domain → Prop

/-- A role restriction talks about successors of the current element. -/
def Concept.Holds (expression : Concept) (interpretation :
    Interpretation Domain)
    (element : Domain) : Prop :=
  match expression with
  | .named name => interpretation.concept name element
  | .top => True
  | .bottom => False
  | .neg body => ¬ body.Holds interpretation element
  | .conj left right => left.Holds interpretation element ∧ right.Holds
    interpretation element
  | .disj left right => left.Holds interpretation element ∨ right.Holds
    interpretation element
  | .some role filler =>
    ∃ target, interpretation.role role element target ∧ filler.Holds
      interpretation target
  | .all role filler =>
    ∀ target, interpretation.role role element target → filler.Holds
      interpretation target

def Inclusion.Holds (inclusion : Inclusion) (interpretation :
    Interpretation Domain) : Prop :=
  ∀ element, inclusion.sub.Holds interpretation element →
    inclusion.sup.Holds interpretation element

def Satisfies (interpretation : Interpretation Domain) (axioms : List
    Inclusion) : Prop :=
  ∀ inclusion ∈ axioms, inclusion.Holds interpretation

/-- Entailment ranges over all models, of any domain size. -/
def Entails (axioms : List Inclusion) (claim : Inclusion) : Prop :=
  ∀ (Domain : Type u) (interpretation : Interpretation Domain),
    Satisfies interpretation axioms → claim.Holds interpretation

def HasCountermodel (axioms : List Inclusion) (claim : Inclusion) : Prop
    :=
  ∃ (Domain : Type u) (interpretation : Interpretation Domain),
    Satisfies interpretation axioms ∧ ¬ claim.Holds interpretation

namespace Examples

/-- A one-element domain with no role edges makes the universal
restriction hold at its only element and the existential restriction
fail there. -/
theorem emptyWorksCountermodel :
    HasCountermodel.{0} [] ⟨.all "Works" (.named "Organization"), .some
      "Works" .top⟩ := by
  let interpretation : Interpretation Unit :=
    { nonempty := ⟨()⟩
      concept := fun _ _ => False
      role := fun _ _ _ => False }
  refine ⟨Unit, interpretation, ?_, ?_⟩
  · simp [Satisfies]
  · simp [interpretation, Inclusion.Holds, Concept.Holds]

end Examples

end LogicDsl.O1
