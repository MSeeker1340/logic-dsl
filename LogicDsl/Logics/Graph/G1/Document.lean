import LogicDsl.Logics.Graph.G1.Elaboration

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.G1

open Lean Elab Command

syntax "dsl" &"g1" "{" (g1Item ";")* "}" : command

def elabItem (context : Context) (item : TSyntax `g1Item) : CoreM Context := do
  match item with
  | `(g1Item| $source:g1Input) => elabInput context source
  | `(g1Item| #check $source:g1Triple) =>
    let triple ← elabTriple context source
    logInfoAt item (toString (context.graph.contains triple))
    return context
  | _ => throwErrorAt item "unrecognized G1 item"

elab_rules : command
  | `(dsl g1 { $[$items:g1Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : Context)

/-!
Both facts use the same blank node. A check with its handle inspects that node
in this graph. Quoting the handle instead refers to a named term.
-/
dsl g1 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "works_at", workplace);
  OrgGraph(workplace, "is_instance_of", "lab_class");
  #check OrgGraph(workplace, "is_instance_of", "lab_class");
  -- true
  #check OrgGraph("workplace", "is_instance_of", "lab_class");
  -- false
}

end LogicDsl.G1
