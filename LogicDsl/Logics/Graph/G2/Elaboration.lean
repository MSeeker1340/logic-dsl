import LogicDsl.Logics.Graph.G1.Elaboration
import LogicDsl.Logics.Graph.G2.AbstractSyntax
import LogicDsl.Logics.Graph.G2.Grammar

set_option doc.verso true

namespace LogicDsl.G2

open Lean

structure Context where
  input : G1.Context := {}
  assertions : Ontology := {}

def Context.ontology (context : Context) : Ontology :=
  context.assertions.insertMany (context.input.graph.toList.map
    Statement.triple)

def elabAssertion (context : G1.Context) (source : TSyntax `g2Assertion)
    : CoreM Statement := do
  match source with
  | `(g2Assertion| instance_of($node:g1Node, $cls:g1Node)) =>
    return .instanceOf (← G1.elabNode context node) (← G1.elabNode
      context cls)
  | `(g2Assertion| subclass($narrower:g1Node, $broader:g1Node)) =>
    return .subclass (← G1.elabNode context narrower) (← G1.elabNode
      context broader)
  | `(g2Assertion| subproperty($narrower:str, $broader:str)) =>
    return .subproperty narrower.getString broader.getString
  | `(g2Assertion| domain($property:str, $cls:g1Node)) =>
    return .domain property.getString (← G1.elabNode context cls)
  | `(g2Assertion| range($property:str, $cls:g1Node)) =>
    return .range property.getString (← G1.elabNode context cls)
  | _ => throwErrorAt source
    "expected a G2 schema statement or class membership"

end LogicDsl.G2
