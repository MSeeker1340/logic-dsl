import LogicDsl.Logics.Graph.G1
import LogicDsl.Logics.Graph.G2.Elaboration
import LogicDsl.Logics.Graph.G2.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A G2 check asks whether a statement is in the closure of the ontology
at the request. The block still processes inputs from top to bottom.
When it reaches a check, it materializes the current ontology, tests
for the requested triple or assertion, and returns the context.
Later assertions can therefore change the result of the same request.
-/
namespace LogicDsl.G2

open Lean Elab Command

syntax "dsl" &"g2" "{" (g2Item ";")* "}" : command

private def elabItem (context : Context) (item : TSyntax `g2Item) :
    CoreM Context := do
  match item with
  | `(g2Item| $source:g1Input) =>
    return { context with input := ← G1.elabInput context.input source }
  | `(g2Item| $source:g2Assertion) =>
    return { context with assertions := context.assertions.insert (←
      elabAssertion context.input source) }
  | `(g2Item| #check $source:g1Triple) =>
    let triple ← G1.elabTriple context.input source
    logInfoAt item (toString ((materialize context.ontology).contains
      (.triple triple)))
    return context
  | `(g2Item| #check $source:g2Assertion) =>
    let assertion ← elabAssertion context.input source
    logInfoAt item (toString ((materialize context.ontology).contains
      assertion))
    return context
  | _ => throwErrorAt item "unrecognized G2 item"

elab_rules : command
  | `(dsl g2 { $[$items:g2Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : Context)

/-!
# Classifying a workplace

The workplace belongs to the lab class. The example first records an
ordinary edge labeled {lit}`"subclass"` between the class nodes, then
adds an explicit subclass statement between them. Predict which of the
first two checks can use the subclass rule.

The final two checks follow the other chain. Alice works at the blank
workplace. A subproperty statement makes that an affiliation, and the
range statement classifies the object of that affiliation.
-/
dsl g2 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "works_at", workplace);
  instance_of(workplace, "lab_class");
  OrgGraph("lab_class", "subclass", "organization_class");
  #check instance_of(workplace, "organization_class");
  subclass("lab_class", "organization_class");
  #check instance_of(workplace, "organization_class");
  subproperty("works_at", "affiliated_with");
  range("affiliated_with", "affiliation_class");
  #check OrgGraph("alice", "affiliated_with", workplace);
  #check instance_of(workplace, "affiliation_class");
}

/-!
The first check returns {lit}`false`. The ordinary edge is a triple, and
the subclass rule needs a subclass statement. The second returns
{lit}`true` because the explicit inclusion supplies that premise. The
third finds the derived affiliation edge. The fourth finds the workplace
membership after the range rule uses that edge.

Closure answers which statements these rules derive. We next ask
which assignments fit a pattern of graph edges.
-/
end LogicDsl.G2
