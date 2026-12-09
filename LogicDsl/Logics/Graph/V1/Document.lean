import LogicDsl.Logics.Graph.G1
import LogicDsl.Logics.Graph.G1.Answers
import LogicDsl.Logics.Graph.V1.Elaboration
import LogicDsl.Logics.Graph.V1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.V1

open Lean Elab Command
open LogicDsl.Utilities (identifierName)

syntax "dsl" &"v1" "{" (v1Item ";")* "}" : command

private def elabItem (context : Context) (item : TSyntax `v1Item) : CoreM Context := do
  match item with
  | `(v1Item| $source:g1Item) =>
    if let some name := G1.declaredName source then
      discard (context.checkNewName name)
    return { context with input := ← G1.elabItem context.input source }
  | `(v1Item| $source:v1Definition) => elabDefinition context source
  | `(v1Item| #validate $target:ident) =>
    let name := identifierName target
    let some predicate := context.predicates[name]?
      | throwErrorAt target "unknown validation predicate '{name}'"
    logInfoAt item (G1.formatAnswers predicate.parameters (predicate.violations context.input.graph))
    return context
  | _ => throwErrorAt item "unrecognized V1 item"

elab_rules : command
  | `(dsl v1 { $[$items:v1Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : Context)

/-!
The antecedent selects people by looking for an edge with the example's
chosen property, `"has_class"`. The implication requires each selected
person to have an employer recorded in the supplied graph.
-/
dsl v1 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "has_class", "person_class");
  OrgGraph("ben", "has_class", "person_class");
  OrgGraph("alice", "works_at", workplace);
  def EmployerPresent(person) :=
    OrgGraph(person, "has_class", "person_class") →
    (∃ org, OrgGraph(person, "works_at", org));
  #validate EmployerPresent;
  -- [{person: "ben"}]
  OrgGraph("ben", "works_at", "clinic");
  #validate EmployerPresent;
  -- []
}

end LogicDsl.V1
