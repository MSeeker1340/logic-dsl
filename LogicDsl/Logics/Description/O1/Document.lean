import LogicDsl.Logics.Description.O1.Check
import LogicDsl.Logics.Description.O1.Elaboration
import LogicDsl.Logics.Description.O1.Semantics
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O1

open Lean Elab Command

/-!
An ontology document collects vocabulary declarations and
axioms. A `#check` asks whether the preceding axioms entail
an inclusion, using the vocabulary declared so far. It leaves
those axioms available for subsequent checks. The command uses
the elaborator to construct each inclusion and calls the entailment
checker on the resulting trees.
-/

declare_syntax_cat o1Item
syntax o1Decl : o1Item
syntax o1Inclusion : o1Item
syntax "#check" o1Inclusion : o1Item

syntax (priority := 670) "dsl" "{" (o1Item ";")* "}" : command
syntax "dsl" &"o1" "{" (o1Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `o1Item)) : CoreM Unit
    := do
  let mut context : Context := {}
  let mut axioms : Array Inclusion := #[]
  for item in items do
    match item with
    | `(o1Item| $source:o1Decl) =>
      context ← elabDeclaration context source
    | `(o1Item| $source:o1Inclusion) =>
      axioms := axioms.push (← elabInclusion context source)
    | `(o1Item| #check $source:o1Inclusion) =>
      let claim ← elabInclusion context source
      logInfoAt item (if entails axioms.toList claim then "Entailed."
        else "Not entailed.")
    | _ => throwErrorAt item "unrecognized O1 item"

elab_rules : command
  | `(dsl { $[$items:o1Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl o1 { $[$items:o1Item;]* }) => liftCoreM (elabDocument items)

/-!
In this document, each `LabStaff` member has a `Works` successor
in `Organization`. Can such a member fail `∃ Works.⊤`? Try
assigning it that failure. The checker would have to forbid
all outgoing `Works` edges while requiring an organization
witness. That removes the proposed violation type, so we
expect `Entailed.`
-/

dsl o1 {
  def Organization(org);
  def Works(person, org);
  def Employed(person) := ∃ Works.Organization;
  def LabStaff(person);
  LabStaff ⊑ Employed;
  #check LabStaff ⊑ ∃ Works.⊤;
}

/-!
The next document starts with new vocabulary and an empty list of
axioms. Recall the model with no `Works` edges. Its element meets
`∀ Works.Organization` and lacks a witness for `∃ Works.⊤`.
Its type can survive because neither of those values requires a
witness. We expect `Not entailed.` The document prints the
decision, and the earlier Lean example supplies the model.
-/

dsl o1 {
  def Organization(org);
  def Works(person, org);
  #check (∀ Works.Organization) ⊑ ∃ Works.⊤;
}

/-!
An inclusion tells us what follows when an arbitrary element
belongs to a concept. To apply such information to a named
individual, we need a sentence that can assert the individual's
membership in the first place.
-/

end LogicDsl.O1
