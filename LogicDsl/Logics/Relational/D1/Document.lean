import LogicDsl.Logics.Relational.D1.Elaboration
import LogicDsl.Logics.Relational.D1.Evaluation
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Each request closes the facts under the rules visible at that point.
The context stores the asserted facts separately from this computed closure.
-/

namespace LogicDsl.D1

open Lean Elab Command

declare_syntax_cat d1Item
syntax f0Decl : d1Item
syntax f0Atom : d1Item
syntax d1Rule : d1Item
syntax "#check" f0Atom : d1Item
syntax "#query" ident : d1Item

-- Earlier fragments can keep handling documents in their own grammar.
syntax (priority := 900) "dsl" "{" (d1Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `d1Item)) : CoreM Unit := do
  let mut context : F0.Context := {}
  let mut facts : F0.FactSet := {}
  let mut rules : List Rule := []
  for item in items do
    match item with
    | `(d1Item| $declaration:f0Decl) =>
      context ← F0.elabDeclaration context declaration
    | `(d1Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom context source)
    | `(d1Item| $source:d1Rule) =>
      rules := (← elabRule context source) :: rules
    | `(d1Item| #check $source:f0Atom) =>
      let atom ← F0.elabAtom context source
      logInfoAt item (toString ((materialize facts rules).contains atom))
    | `(d1Item| #query $name:ident) =>
      let signature ← F0.lookupRelation context name
      let tuples := (materialize facts rules).tuples signature.name
      logInfoAt item (Utilities.formatAssignments signature.labels tuples)
    | _ => throwErrorAt item "unrecognized D1 item"

elab_rules : command
  | `(dsl { $[$items:d1Item;]* }) => liftCoreM (elabDocument items)

namespace Examples

dsl {
  def Edge(src, dst);
  def Reach(src, dst);
  Edge("a", "b");
  Edge("b", "c");
  Edge("c", "d");
  #check Reach("a", "d"); -- false
  ∀ x y, Edge(x, y) → Reach(x, y);
  ∀ x y z, Edge(x, y) ∧ Reach(y, z) → Reach(x, z);
  #check Reach("a", "d"); -- true
  #query Reach;
  -- [{src: "a", dst: "b"}, {src: "a", dst: "c"}, {src: "a", dst: "d"},
  --  {src: "b", dst: "c"}, {src: "b", dst: "d"}, {src: "c", dst: "d"}]
}

dsl {
  def Ready();
  def Vertex(node);
  def Candidate(node);
  Ready();
  ∀ node, Ready() → Candidate(node);
  #query Candidate; -- []
  Vertex("a");
  #query Candidate; -- [{node: "a"}]
}

end Examples

end LogicDsl.D1
