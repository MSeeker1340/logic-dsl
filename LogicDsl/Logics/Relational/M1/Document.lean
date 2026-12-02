import LogicDsl.Logics.Relational.M1.Elaboration
import LogicDsl.Logics.Relational.M1.Search
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Each request searches all declarations and sentences above it. The displayed
domain includes atoms that occur in no tuple. When several DSLs are imported,
`dsl m1 { … }` selects this language explicitly.
-/

namespace LogicDsl.M1

open Lean Elab Command

declare_syntax_cat m1Item
syntax r1Decl : m1Item
syntax m1Formula : m1Item
syntax "#query" &"model" " for " num : m1Item

syntax (priority := 680) "dsl" "{" (m1Item ";")* "}" : command
syntax "dsl" &"m1" "{" (m1Item ";")* "}" : command

private def renderModel (declarations : Array R1.Declaration) (model : Model) : String :=
  let domain := "[" ++ String.intercalate ", " (model.domain.map reprStr) ++ "]"
  let relations := declarations.toList.map fun declaration =>
    let signature := declaration.signature
    let tuples := model.relations[signature.name]?.getD []
    signature.name ++ " = " ++ Utilities.formatAssignments signature.labels tuples
  String.intercalate "\n" (("Domain = " ++ domain) :: relations)

private def elabDocument (items : Array (TSyntax `m1Item)) : CoreM Unit := do
  let mut context : R1.Context := {}
  let mut constraints : Array Formula := #[]
  for item in items do
    match item with
    | `(m1Item| $source:r1Decl) =>
      context ← R1.elabDeclaration context source
    | `(m1Item| $source:m1Formula) =>
      constraints := constraints.push (← elabFormula ⟨context.signatures, []⟩ source)
    | `(m1Item| #query model for $bound:num) =>
      let scope := bound.getNat
      match findModel context.declarations constraints scope with
      | some model => logInfoAt item (renderModel context.declarations model)
      | none => logInfoAt item s!"No model within scope {scope}."
    | _ => throwErrorAt item "unrecognized M1 item"

elab_rules : command
  | `(dsl { $[$items:m1Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl m1 { $[$items:m1Item;]* }) => liftCoreM (elabDocument items)

dsl {
  def Person(person);
  def Works(person, org);
  def Employed(person) := π(person) Works;
  Person("alice");
  ∀ p, Person(p) → p ∈ Employed;
  ∀ p, ¬ Works(p, p);
  #query model for 1; -- No model within scope 1.
  #query model for 3;
  -- Domain = ["alice", "$0"]
  -- Person = [{person: "alice"}]
  -- Works = [{person: "alice", org: "$0"}]
  -- Employed = [{person: "alice"}]
}

/-!
Two named vertices can reach each other by a single edge. Here the constraint
excludes that edge, so a satisfying graph needs a third vertex.
-/

dsl {
  def Edge(src, dst);
  ("start", "end") ∈ ⁺ Edge;
  ¬ Edge("start", "end");
  #query model for 2; -- No model within scope 2.
  #query model for 3;
  -- Domain = ["end", "start", "$0"]
  -- Edge = [{src: "$0", dst: "end"}, {src: "start", dst: "$0"}]
}

end LogicDsl.M1
