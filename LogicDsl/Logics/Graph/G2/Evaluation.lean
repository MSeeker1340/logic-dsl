import LogicDsl.Logics.Graph.G1.AbstractSyntax
import Init.Data.List.Nat.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.G2

open LogicDsl.G1 (Graph Node Triple)

private def subclass := "sub_class_of"
private def instanceOf := "is_instance_of"
private def subproperty := "sub_property_of"
private def domain := "has_domain"
private def range := "has_range"

/-!
Read a schema triple alongside a premise. The heads preserve both endpoints
of a lifted edge. Domain and range use the source and target, respectively.
A schema triple can itself be derived and serve as a premise in the next round.
-/
private def derive (schema premise : Triple) : Option Triple :=
  if schema.property == subclass && premise.object == schema.subject &&
      (premise.property == subclass || premise.property == instanceOf) then
    some ⟨premise.subject, premise.property, schema.object⟩
  else
    match schema.subject with
    | .named property =>
      if premise.property != property then none
      else if schema.property == domain then
        some ⟨premise.subject, instanceOf, schema.object⟩
      else if schema.property == range then
        some ⟨premise.object, instanceOf, schema.object⟩
      else if schema.property == subproperty then
        match schema.object with
        | .named broader => some ⟨premise.subject, broader, premise.object⟩
        | .blank _ => none
      else none
    | .blank _ => none

private def transitiveSubproperty (schema premise : Triple) : Option Triple := do
  let .named _ := premise.subject | none
  let .named _ := schema.object | none
  if schema.property == subproperty && premise.property == subproperty &&
      premise.object == schema.subject then
    let .named _ := schema.subject | none
    return ⟨premise.subject, subproperty, schema.object⟩
  else none

def consequences (graph : Graph) : Graph :=
  let triples := graph.toList
  triples.foldl (init := {}) fun heads schema =>
    triples.foldl (init := heads) fun heads premise =>
      let heads := (derive schema premise).elim heads heads.insert
      (transitiveSubproperty schema premise).elim heads heads.insert

/-!
Every new endpoint comes from an existing endpoint. A new property is either
a named term from a schema triple or the built-in instance property. These
bounds give a finite list of possible new triples. The loop removes each
added triple from that list, and stops as soon as there is nothing to add.
-/
private def saturate (graph : Graph) (remaining : List Triple) : Graph :=
  let heads := consequences graph
  let new := remaining.filter heads.contains
  if _grows : 0 < new.length then
    saturate (graph.insertMany new) (remaining.filter (fun triple => !heads.contains triple))
  else graph
termination_by remaining.length
decreasing_by
  simp [new] at _grows
  obtain ⟨triple, available, derived⟩ := _grows
  rw [List.length_unattach, ← List.length_attach (l := remaining)]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨(⟨triple, available⟩ : { value // value ∈ remaining }), by simp,
    by simpa [heads] using derived⟩

/-- Materialize the six selected positive schema rules over the supplied graph. -/
def materialize (graph : Graph) : Graph :=
  let nodes := graph.nodes
  let properties := (instanceOf :: graph.toList.map (·.property) ++ nodes.filterMap
    (fun | .named name => some name | .blank _ => none)).eraseDups
  let candidates := nodes.flatMap fun subject =>
    properties.flatMap fun property =>
      nodes.map fun object => (⟨subject, property, object⟩ : Triple)
  saturate graph (candidates.filter (fun triple => !graph.contains triple))

end LogicDsl.G2
