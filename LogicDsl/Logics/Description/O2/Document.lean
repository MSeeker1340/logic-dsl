import LogicDsl.Logics.Description.O1
import LogicDsl.Logics.Description.O2.Elaboration
import LogicDsl.Logics.Description.O2.Semantics

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O2

open Lean Elab Command

deriving instance ToExpr for Sentence

declare_syntax_cat o2Item
syntax o1Decl : o2Item
syntax "def" ident : o2Item
syntax o2Sentence : o2Item
syntax "#check" o2Sentence (o1Evidence)? : o2Item

syntax (priority := 660) "dsl" "{" (o2Item ";")* "}" : command
syntax "dsl" &"o2" "{" (o2Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `o2Item)) : CommandElabM Unit := do
  let mut context : Context := {}
  let mut sentences : Array Sentence := #[]
  for item in items do
    match item with
    | `(o2Item| $source:o1Decl) =>
      context ← liftCoreM (elabDeclaration context source)
    | `(o2Item| def $name:ident) =>
      context ← liftCoreM (elabIndividual context name)
    | `(o2Item| $source:o2Sentence) =>
      sentences := sentences.push (← liftCoreM (elabSentence context source))
    | `(o2Item| #check $source:o2Sentence $[$evidence:o1Evidence]?) =>
      let claim ← liftCoreM (elabSentence context source)
      let premises := toExpr sentences.toList
      let conclusion := toExpr claim
      let entailment := mkApp2 (mkConst ``Entails [.param `u]) premises conclusion
      let countermodel := mkApp2 (mkConst ``HasCountermodel [.zero]) premises conclusion
      let automatic ← `(term| by
        simp only [Entails, Satisfies, Sentence.Holds, O1.Inclusion.Holds, O1.Concept.Holds,
          List.forall_mem_cons, List.not_mem_nil, imp_true_iff]
        grind)
      O1.elabCheck item evidence entailment countermodel automatic
    | _ => throwErrorAt item "unrecognized O2 item"

elab_rules : command
  | `(dsl { $[$items:o2Item;]* }) => elabDocument items
  | `(dsl o2 { $[$items:o2Item;]* }) => elabDocument items

/-!
In the countermodel, both declared names denote `false`. The only parent
target is `true`, which has no declared name.
-/

dsl o2 {
  def Person(person);
  def Parent(child, parent);
  def HasParent(person) := ∃ Parent.Person;
  Person ⊑ HasParent;
  def alice;
  def bob;
  Person(alice);
  Person(bob);
  #check HasParent(alice);
  -- Entailed.
  #check Parent(alice, bob) with countermodel (by
    refine ⟨Bool, {
      nonempty := ⟨false⟩
      concept := fun name _ => name = "Person"
      role := fun name _ target => name = "Parent" ∧ target = true
      individual := fun _ => false
    }, ?_, ?_⟩
    · simp [Satisfies, Sentence.Holds, O1.Inclusion.Holds, O1.Concept.Holds]
    · simp [Sentence.Holds]);
  -- Not entailed. Countermodel verified.
  Parent(alice, bob);
  #check Parent(alice, bob);
  -- Entailed.
}

end LogicDsl.O2
