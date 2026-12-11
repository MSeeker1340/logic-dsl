import LogicDsl.Logics.Description.O1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O1

/-!
An *interpretation* chooses a nonempty domain and gives meaning to
the primitive vocabulary on it. A unary predicate marks the
members of a named concept and a binary predicate specifies the
edges of a named role. Lean's {lit}`Prop` lets us express these meanings
for arbitrary domains without supplying an enumeration of elements
or a procedure for deciding membership.
-/

universe u

/-- An interpretation chooses a subset for each concept name and a
relation for each role name on a nonempty domain. -/
structure Interpretation (Domain : Type u) where
  nonempty : Nonempty Domain
  concept : String → Domain → Prop
  role : String → Domain → Domain → Prop

/-!
To interpret a concept, we ask whether it holds at a particular
element. Boolean connectives combine tests at that element. A
restriction follows the named role out of that element and tests
its filler at the target. For {lit}`∃`, the edge and the filler
membership must both hold at some target. For {lit}`∀`, the edge is
the premise of an implication, so only targets reached by that
role matter.
-/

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

/-!
An inclusion makes a membership implication at every domain
element. The asserted inclusions are the ontology's *axioms*.
An interpretation that satisfies every axiom is a *model* of the
ontology. Entailment quantifies over these models. If we assume that
a model satisfies
{lit}`LabStaff ⊑ ∃ Works.Organization` and choose a member of
{lit}`LabStaff`, the axiom gives us a workplace witness. The same
witness belongs to {lit}`⊤`, so every such model also satisfies
{lit}`LabStaff ⊑ ∃ Works.⊤`.

To refute entailment, a *countermodel* must satisfy all the
axioms and falsify the claim. The claim here is itself an
inclusion, so falsifying it takes one element on its left
that fails its right.
-/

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

/-!
Does {lit}`∀ Works.Organization` also imply {lit}`∃ Works.⊤`? Give the
interpretation just one element and no role edges. At that
element every possible antecedent in the universal restriction
is false. The existential restriction needs an edge, and
there is none. The Lean proof uses {lit}`Unit` for the domain. Its
first goal checks the empty list of axioms, and its second
simplifies the two membership tests at the sole element.

These definitions give us the meaning of the restrictions.
Next we need a way to write them and declare their vocabulary.
-/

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
