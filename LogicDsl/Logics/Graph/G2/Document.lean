import LogicDsl.Logics.Graph.G1
import LogicDsl.Logics.Graph.G2.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.G2

open Lean Elab Command

syntax "dsl" &"g2" "{" (g1Item ";")* "}" : command

private def elabItem (context : G1.Context) (item : TSyntax `g1Item) : CoreM G1.Context := do
  match item with
  | `(g1Item| $source:g1Input) => G1.elabInput context source
  | `(g1Item| #check $source:g1Triple) =>
    let triple ← G1.elabTriple context source
    logInfoAt item (toString ((materialize context.graph).contains triple))
    return context
  | _ => throwErrorAt item "unrecognized G2 item"

elab_rules : command
  | `(dsl g2 { $[$items:g1Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : G1.Context)

/-!
The first check sees the recorded graph before the class inclusion. The last
check needs both the subproperty step and the range step.
-/
dsl g2 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "works_at", workplace);
  OrgGraph(workplace, "is_instance_of", "lab_class");
  #check OrgGraph(workplace, "is_instance_of", "organization_class");
  -- false
  OrgGraph("lab_class", "sub_class_of", "organization_class");
  #check OrgGraph(workplace, "is_instance_of", "organization_class");
  -- true
  OrgGraph("works_at", "sub_property_of", "affiliated_with");
  OrgGraph("affiliated_with", "has_range", "affiliation_class");
  #check OrgGraph("alice", "affiliated_with", workplace);
  -- true
  #check OrgGraph(workplace, "is_instance_of", "affiliation_class");
  -- true
}

end LogicDsl.G2
