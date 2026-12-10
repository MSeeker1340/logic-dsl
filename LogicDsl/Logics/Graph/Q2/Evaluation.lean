import LogicDsl.Logics.Graph.Q2.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.Q2

open LogicDsl.G1 (Graph Node Triple)

abbrev Assignment := Std.HashMap String Node

private def matchTerm (assignment : Assignment) (term : Term) (value :
    Node) : Option Assignment :=
  match term with
  | .named name => if value == .named name then some assignment else
    none
  | .variable name =>
    match assignment[name]? with
    | some previous => if previous == value then some assignment else
      none
    | none => some (assignment.insert name value)

private def matchTriple (pattern : Pattern) (assignment : Assignment)
    (triple : Triple) :
    Option Assignment := do
  let assignment ← matchTerm assignment pattern.subject triple.subject
  let assignment ← matchTerm assignment pattern.property (.named
    triple.property)
  matchTerm assignment pattern.object triple.object

/-!
A join extends each assignment with the triples that agree with it. The
last step reads the requested columns from every solution. Equal rows
survive because the result is a list.
-/
def Query.answers (query : Query) (graph : Graph) : List (List Node) :=
  let triples := graph.toList
  let solutions := query.patterns.foldl (init := [({} : Assignment)])
    fun assignments pattern =>
    assignments.flatMap fun assignment => triples.filterMap (matchTriple
      pattern assignment)
  solutions.filterMap fun assignment => query.labels.mapM (fun label =>
    assignment[label]?)

end LogicDsl.Q2
