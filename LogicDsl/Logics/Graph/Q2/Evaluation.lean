import LogicDsl.Logics.Graph.Q2.AbstractSyntax

set_option doc.verso true

/-!
An *assignment* associates pattern variables with graph values. Matching
a term against a triple value can extend the assignment. A quoted term
requires the corresponding named value. The first occurrence of a
variable binds it, and every later occurrence must agree with that
binding. In {lit}`matchTriple`, we pass the assignment from each slot to
the next, treating the edge's property as a named value.
-/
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
To match a conjunction, start with a list containing one empty
assignment. For each pattern, try every graph triple against each
assignment so far. Keep an extension for every matching triple.
The shared variable in the employment and location patterns
therefore requires the location edge to start at the employer
bound by the employment edge.

The answers form a *bag*: each full match contributes one row,
and equal rows still count separately. Projection reads the output
labels from each assignment without discarding equal rows. A list
preserves that multiplicity. The checked definitions ensure each
selected column has a binding, so reading the columns succeeds
for every full match.
-/
def Query.answers (query : Query) (graph : Graph) : List (List Node) :=
  let triples := graph.toList
  let solutions := query.patterns.foldl (init := [({} : Assignment)])
    fun assignments pattern =>
    assignments.flatMap fun assignment => triples.filterMap (matchTriple
      pattern assignment)
  solutions.filterMap fun assignment => query.labels.mapM (fun label =>
    assignment[label]?)

/-!
The same evaluator can show a row with every variable of the
pattern or, after projection, a row with just the chosen values.
-/
end LogicDsl.Q2
