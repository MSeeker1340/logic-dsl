import LogicDsl.Logics.Description.O1.Check

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O1

open Lean Elab Command

declare_syntax_cat o1Item
syntax o1Decl : o1Item
syntax o1Inclusion : o1Item
syntax "#check" o1Inclusion (o1Evidence)? : o1Item

syntax (priority := 670) "dsl" "{" (o1Item ";")* "}" : command
syntax "dsl" &"o1" "{" (o1Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `o1Item)) : CommandElabM Unit := do
  let mut context : Context := {}
  let mut axioms : Array Inclusion := #[]
  for item in items do
    match item with
    | `(o1Item| $source:o1Decl) =>
      context ← liftCoreM (elabDeclaration context source)
    | `(o1Item| $source:o1Inclusion) =>
      axioms := axioms.push (← liftCoreM (elabInclusion context source))
    | `(o1Item| #check $source:o1Inclusion $[$evidence:o1Evidence]?) =>
      let claim ← liftCoreM (elabInclusion context source)
      let premises := toExpr axioms.toList
      let conclusion := toExpr claim
      let entailment := mkApp2 (mkConst ``Entails [.param `u]) premises conclusion
      let countermodel := mkApp2 (mkConst ``HasCountermodel [.zero]) premises conclusion
      let automatic ← `(term| by
        simp only [Entails, Satisfies, Inclusion.Holds, Concept.Holds,
          List.forall_mem_cons, List.not_mem_nil, imp_true_iff]
        grind)
      elabCheck item evidence entailment countermodel automatic
    | _ => throwErrorAt item "unrecognized O1 item"

elab_rules : command
  | `(dsl { $[$items:o1Item;]* }) => elabDocument items
  | `(dsl o1 { $[$items:o1Item;]* }) => elabDocument items

dsl o1 {
  def Organization(org);
  def Works(person, org);
  def Employed(person) := ∃ Works.Organization;
  def LabStaff(person);
  LabStaff ⊑ Employed;
  #check LabStaff ⊑ ∃ Works.⊤;
  -- Entailed.
}

/-!
If the role has no edges, every successor belongs to `Organization`
vacuously. Existence still requires an edge.
-/

dsl o1 {
  def Organization(org);
  def Works(person, org);
  #check (∀ Works.Organization) ⊑ ∃ Works.⊤ with countermodel (by
    refine ⟨Unit, ⟨⟨()⟩, fun _ _ => False, fun _ _ _ => False⟩, ?_, ?_⟩
    · simp [Satisfies]
    · simp [Inclusion.Holds, Concept.Holds]);
  -- Not entailed. Countermodel verified.
}

end LogicDsl.O1
