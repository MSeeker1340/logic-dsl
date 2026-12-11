import LogicDsl.Logics.Description.O1.Semantics
import LogicDsl.Logics.Description.O2.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O2

/-!
A name's *denotation* is the element it picks out in an
interpretation. To interpret assertions we extend the O1
interpretation with a function from names to domain elements.
Two names can denote the same element. The domain may also
contain elements that no declared name denotes. An existential
restriction can use any element as a witness, including an
unnamed one.
-/

universe u

/-- Individual names denote domain elements. Several names may denote
the same element, and domain elements need no name. -/
structure Interpretation (Domain : Type u) extends O1.Interpretation
  Domain where
  individual : String → Domain

/-!
A concept assertion evaluates the concept at the element
denoted by the name. A role assertion tests the role predicate
on two denotations, in the order written. Inclusions still
range over all elements, so we pass them the O1 part of the
interpretation. Satisfying the ontology now requires satisfying
every inclusion and assertion. Entailment still requires the
claim to hold in every such model.
-/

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

/-!
Suppose every person has a parent who is a person, and both
Alice and Bob are people. Alice has a parent in every model,
so {lit}`(∃ Parent.Person)(alice)` follows. Must Bob be that parent?
Use the two elements of {lit}`Bool` as the domain. Both names denote
{lit}`false`, both elements belong to {lit}`Person`, and {lit}`true` is
the sole parent target for each element. The name function sends
every string to {lit}`false`, leaving {lit}`true` unnamed. Every
person has the required witness. The claim
{lit}`Parent(alice, bob)` would require a {lit}`Parent` edge to
{lit}`false`, which the model lacks.

The proof exhibits this model and simplifies the three premises
and the failed role test. The grammar next marks the positions
of individual names in the surface language. An interpretation
gives those names their denotations.
-/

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
