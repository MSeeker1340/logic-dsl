import LogicDsl.Logics.Relational.D2.Elaboration
import LogicDsl.Logics.Relational.D2.Evaluation
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A rule enters the document's context only after the resulting program
passes the dependency check. Each request uses the current facts and
rules, so a later assertion can change the result of a negated premise.
-/

namespace LogicDsl.D2

open Lean Elab Command

declare_syntax_cat d2Item
syntax f0Decl : d2Item
syntax f0Atom : d2Item
syntax d2Rule : d2Item
syntax "#check" f0Atom : d2Item
syntax "#query" ident : d2Item

-- Use the D1 grammar for positive documents when both entry points are imported.
syntax (priority := 800) "dsl" "{" (d2Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `d2Item)) : CoreM Unit := do
  let mut context : F0.Context := {}
  let mut facts : F0.FactSet := {}
  let mut program := StratifiedProgram.empty
  for item in items do
    match item with
    | `(d2Item| $declaration:f0Decl) =>
      context ← F0.elabDeclaration context declaration
    | `(d2Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom context source)
    | `(d2Item| $source:d2Rule) =>
      let rule ← elabRule context source
      match stratify (rule :: program.rules) with
      | .ok extended => program := extended
      | .error message => throwErrorAt source message
    | `(d2Item| #check $source:f0Atom) =>
      let atom ← F0.elabAtom context source
      logInfoAt item (toString ((materialize facts program).contains atom))
    | `(d2Item| #query $name:ident) =>
      let signature ← F0.lookupRelation context name
      let tuples := (materialize facts program).tuples signature.name
      logInfoAt item (Utilities.formatAssignments signature.labels tuples)
    | _ => throwErrorAt item "unrecognized D2 item"

elab_rules : command
  | `(dsl { $[$items:d2Item;]* }) => liftCoreM (elabDocument items)

namespace Examples

/-!
The rule deriving `Blocked("c")` needs a derived `Reach` fact.
The rule for `Allowed` tests both the asserted and derived blockages
after the lower stratum is complete.
-/

dsl {
  def Edge(src, dst);
  def Reach(src, dst);
  def Blocked(node);
  def Allowed(src, dst);
  Edge("a", "b");
  Edge("b", "c");
  Edge("c", "d");
  Blocked("b");
  ∀ x y, Edge(x, y) → Reach(x, y);
  ∀ x y z, Edge(x, y) ∧ Reach(y, z) → Reach(x, z);
  ∀ x, Reach(x, "c") → Blocked("c");
  ∀ x z, Reach(x, z) ∧ ¬Blocked(z) → Allowed(x, z);
  #query Allowed;
  -- [{src: "a", dst: "d"}, {src: "b", dst: "d"}, {src: "c", dst: "d"}]
  Blocked("d");
  #query Allowed; -- []
}

end Examples

end LogicDsl.D2
