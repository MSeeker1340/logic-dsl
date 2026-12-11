import LogicDsl.Logics.Description.O1
import LogicDsl.Logics.Description.O2.Check
import LogicDsl.Logics.Description.O2.Elaboration
import LogicDsl.Logics.Description.O2.Semantics

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O2

open Lean Elab Command

/-!
Each O2 document starts with an empty ontology. In addition to
O1's vocabulary and inclusions, it accepts individual
declarations and assertions. A bare `def alice` makes an
individual name available. An inclusion or assertion can be a
premise or a `#check` claim. The elaborator adds premises to
the sentence list and checks claims against the current list.
-/

declare_syntax_cat o2Item
syntax o1Decl : o2Item
syntax "def" ident : o2Item
syntax o2Sentence : o2Item
syntax "#check" o2Sentence : o2Item

syntax (priority := 660) "dsl" "{" (o2Item ";")* "}" : command
syntax "dsl" &"o2" "{" (o2Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `o2Item)) : CoreM Unit
    := do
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
      logInfoAt item (if entails sentences.toList claim then "Entailed."
        else "Not entailed.")
    | _ => throwErrorAt item "unrecognized O2 item"

elab_rules : command
  | `(dsl { $[$items:o2Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl o2 { $[$items:o2Item;]* }) => liftCoreM (elabDocument items)

/-!
This ontology says that every person has a parent who is a
person and that Alice and Bob are people. At the first check,
`HasParent(alice)` must hold because the inclusion applies to
Alice. At the second, recall the countermodel in which both
names denote `false` and only `true` is a parent target.
Can either check change the ontology? Both leave the premises
as they found them. The following bare assertion supplies
`Parent(alice, bob)` as a premise, so the edge is
entailed at the final check.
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
  #check Parent(alice, bob);
  Parent(alice, bob);
  #check Parent(alice, bob);
}

/-!
The three results distinguish what the ontology requires of a
witness, what it says about a particular pair of names, and
what changes when we add an assertion. A model that satisfies
the earlier premises can fail the named edge. Once we supply
that edge, every model of the new premises must satisfy it.
-/

end LogicDsl.O2
