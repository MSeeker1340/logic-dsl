import LogicDsl.Logics.Description.O1
import LogicDsl.Logics.Description.O2.Check
import LogicDsl.Logics.Description.O2.Elaboration
import LogicDsl.Logics.Description.O2.Semantics

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O2

open Lean Elab Command

declare_syntax_cat o2Item
syntax o1Decl : o2Item
syntax "def" ident : o2Item
syntax o2Sentence : o2Item
syntax "#check" o2Sentence : o2Item

syntax (priority := 660) "dsl" "{" (o2Item ";")* "}" : command
syntax "dsl" &"o2" "{" (o2Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `o2Item)) : CoreM Unit := do
  let mut context : Context := {}
  let mut sentences : Array Sentence := #[]
  for item in items do
    match item with
    | `(o2Item| $source:o1Decl) =>
      context ← elabDeclaration context source
    | `(o2Item| def $name:ident) =>
      context ← elabIndividual context name
    | `(o2Item| $source:o2Sentence) =>
      sentences := sentences.push (← elabSentence context source)
    | `(o2Item| #check $source:o2Sentence) =>
      let claim ← elabSentence context source
      logInfoAt item (if entails sentences.toList claim then "Entailed." else "Not entailed.")
    | _ => throwErrorAt item "unrecognized O2 item"

elab_rules : command
  | `(dsl { $[$items:o2Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl o2 { $[$items:o2Item;]* }) => liftCoreM (elabDocument items)

/-!
In the semantics module’s countermodel, both declared names denote
`false`. The only parent target is `true`, which has no declared name.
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
  #check Parent(alice, bob);
  -- Not entailed.
  Parent(alice, bob);
  #check Parent(alice, bob);
  -- Entailed.
}

end LogicDsl.O2
