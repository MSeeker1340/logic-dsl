import LogicDsl.Logics.Graph.G1
import LogicDsl.Logics.Graph.G2.Elaboration
import LogicDsl.Logics.Graph.G2.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.G2

open Lean Elab Command

syntax "dsl" &"g2" "{" (g2Item ";")* "}" : command

private def elabItem (context : Context) (item : TSyntax `g2Item) : CoreM Context := do
  match item with
  | `(g2Item| $source:g1Input) =>
    return { context with input := ← G1.elabInput context.input source }
  | `(g2Item| $source:g2Assertion) =>
    return { context with assertions := context.assertions.insert (← elabAssertion context.input source) }
  | `(g2Item| #check $source:g1Triple) =>
    let triple ← G1.elabTriple context.input source
    logInfoAt item (toString ((materialize context.ontology).contains (.triple triple)))
    return context
  | `(g2Item| #check $source:g2Assertion) =>
    let assertion ← elabAssertion context.input source
    logInfoAt item (toString ((materialize context.ontology).contains assertion))
    return context
  | _ => throwErrorAt item "unrecognized G2 item"

elab_rules : command
  | `(dsl g2 { $[$items:g2Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : Context)

/-!
The recorded edge with property `"sub_class_of"` is an ordinary edge.
The subclass statement that follows gives the instance its broader class.
The last check needs both the subproperty and range statements.
-/
dsl g2 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "works_at", workplace);
  instance_of(workplace, "lab_class");
  OrgGraph("lab_class", "sub_class_of", "organization_class");
  #check instance_of(workplace, "organization_class");
  -- false
  subclass("lab_class", "organization_class");
  #check instance_of(workplace, "organization_class");
  -- true
  subproperty("works_at", "affiliated_with");
  range("affiliated_with", "affiliation_class");
  #check OrgGraph("alice", "affiliated_with", workplace);
  -- true
  #check instance_of(workplace, "affiliation_class");
  -- true
}

end LogicDsl.G2
