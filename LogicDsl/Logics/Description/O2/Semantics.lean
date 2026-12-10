import LogicDsl.Logics.Description.O1.Semantics
import LogicDsl.Logics.Description.O2.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O2

universe u

/-- Individual names denote domain elements. Several names may denote
the same element, and domain elements need no name. -/
structure Interpretation (Domain : Type u) extends O1.Interpretation
  Domain where
  individual : String → Domain

def Sentence.Holds (sentence : Sentence) (interpretation :
    Interpretation Domain) : Prop :=
  match sentence with
  | .inclusion statement => statement.Holds
    interpretation.toInterpretation
  | .instanceOf name concept =>
    concept.Holds interpretation.toInterpretation
      (interpretation.individual name)
  | .related role subject object =>
    interpretation.role role (interpretation.individual subject)
      (interpretation.individual object)

def Satisfies (interpretation : Interpretation Domain) (sentences : List
    Sentence) : Prop :=
  ∀ sentence ∈ sentences, sentence.Holds interpretation

def Entails (sentences : List Sentence) (claim : Sentence) : Prop :=
  ∀ (Domain : Type u) (interpretation : Interpretation Domain),
    Satisfies interpretation sentences → claim.Holds interpretation

def HasCountermodel (sentences : List Sentence) (claim : Sentence) :
    Prop :=
  ∃ (Domain : Type u) (interpretation : Interpretation Domain),
    Satisfies interpretation sentences ∧ ¬ claim.Holds interpretation

namespace Examples

/--
Both names can denote the same person while their parent is unnamed.
-/
theorem unnamedParentCountermodel :
    HasCountermodel.{0}
      [.inclusion ⟨.named "Person", .some "Parent" (.named "Person")⟩,
        .instanceOf "alice" (.named "Person"), .instanceOf "bob" (.named
          "Person")]
      (.related "Parent" "alice" "bob") := by
  let interpretation : Interpretation Bool :=
    { nonempty := ⟨false⟩
      concept := fun name _ => name = "Person"
      role := fun name _ target => name = "Parent" ∧ target = true
      individual := fun _ => false }
  refine ⟨Bool, interpretation, ?_, ?_⟩
  · simp [interpretation, Satisfies, Sentence.Holds, O1.Inclusion.Holds,
    O1.Concept.Holds]
  · simp [interpretation, Sentence.Holds]

end Examples

end LogicDsl.O2
