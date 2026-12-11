import LogicDsl.Logics.Relational.M1.Elaboration
import LogicDsl.Logics.Relational.M1.Search
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A model request asks for a single interpretation that satisfies every
sentence above the request. A ground assertion therefore requires a
tuple in the returned model and leaves room for additional tuples. We
can ask again with a larger bound while keeping the declarations and
constraints in force.

For example, the ground sentence `Person("alice")` tests a candidate
chosen by the search. We can also assert membership in a derived
relation. Its definition then constrains which primitive tuples the
search can choose.

The document reader accumulates the checked constraints alongside R1's
declarations. A successful request displays the whole domain and the
tuples of each primitive and derived relation. When several DSLs are
imported, `dsl m1 { … }` selects this language explicitly.
-/

namespace LogicDsl.M1

open Lean Elab Command

declare_syntax_cat m1Item
syntax r1Decl : m1Item
syntax m1Formula : m1Item
syntax "#query" &"model" " for " num : m1Item

syntax (priority := 680) "dsl" "{" (m1Item ";")* "}" : command
syntax "dsl" &"m1" "{" (m1Item ";")* "}" : command

private def renderModel (declarations : Array R1.Declaration) (model :
    Model) : String :=
  let domain := "[" ++ String.intercalate ", " (model.domain.map
    reprStr) ++ "]"
  let relations := declarations.toList.map fun declaration =>
    let signature := declaration.signature
    let tuples := model.relations[signature.name]?.getD []
    signature.name ++ " = " ++ Utilities.formatAssignments
      signature.labels tuples
  String.intercalate "\n" (("Domain = " ++ domain) :: relations)

private def elabDocument (items : Array (TSyntax `m1Item)) : CoreM Unit
    := do
  let mut context : R1.Context := {}
  let mut constraints : Array Formula := #[]
  for item in items do
    match item with
    | `(m1Item| $source:r1Decl) =>
      context ← R1.elabDeclaration context source
    | `(m1Item| $source:m1Formula) =>
      constraints := constraints.push (← elabFormula
        ⟨context.signatures, []⟩ source)
    | `(m1Item| #query model for $bound:num) =>
      let scope := bound.getNat
      match findModel context.declarations constraints scope with
      | some model => logInfoAt item (renderModel context.declarations
        model)
      | none => logInfoAt item s!"No model within scope {scope}."
    | _ => throwErrorAt item "unrecognized M1 item"

elab_rules : command
  | `(dsl { $[$items:m1Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl m1 { $[$items:m1Item;]* }) => liftCoreM (elabDocument items)

/-!
In the employment document, how many objects do the three constraints
force us to have? Alice must be a person. Her membership in the
projection `Employed` needs a witness in the organization position of
`Works`. The last constraint rules out Alice herself as that witness.
Predict the size of the model printed when the bound rises from one to
three.
-/

dsl {
  def Person(person);
  def Works(person, org);
  def Employed(person) := π(person) Works;
  Person("alice");
  ∀ p, Person(p) → p ∈ Employed;
  ∀ p, ¬ Works(p, p);
  #query model for 1;
  #query model for 3;
}

/-!
The search uses two objects. The fresh name `"$0"` is Alice's employer.
Projecting the printed employment tuple gives exactly the printed
member of `Employed`.

Reachability gives another reason a model may need an unnamed object.
Here the sentences require a positive path from one named endpoint to
the other and forbid the direct edge. Could loops on the two endpoints
satisfy both sentences? Trace the first step on which a path leaves the
start.
-/

dsl {
  def Edge(src, dst);
  ("start", "end") ∈ Edge⁺;
  ¬ Edge("start", "end");
  #query model for 2;
  #query model for 3;
}

/-!
With only the two named objects, leaving the start for the first time
requires the forbidden edge. A third object can serve as an
intermediate vertex. The two printed edges give a positive path through
it while the direct pair stays absent from `Edge`. The search chose the
edges. The meaning of positive closure determined whether those choices
met the constraint.
-/

end LogicDsl.M1
