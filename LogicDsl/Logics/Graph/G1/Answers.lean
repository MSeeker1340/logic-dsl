import LogicDsl.Logics.Graph.G1.AbstractSyntax
import LogicDsl.Utilities.Answers

set_option doc.verso true

/-!
A graph answer displays named nodes as quoted strings and blank nodes as
handles prefixed by {lit}`_:`. A match can therefore display
{lit}`_:workplace` and {lit}`"workplace"` as distinct terms. The answer
utility from the appendix pairs each rendered value with its output
label. For example, a row with a single blank workplace under the label
{lit}`site` appears as {lit}`{site: _:workplace}`. We sort the rendered
rows for display and keep any repetitions.
-/
namespace LogicDsl.G1

def Node.render : Node → String
  | .named name => reprStr name
  | .blank handle => "_:" ++ handle

def formatAnswers (labels : List String) (rows : List (List Node)) :
    String :=
  Utilities.formatRenderedAssignments labels (rows.map (·.map
    Node.render)).mergeSort

/-!
G1 can record edges and check their membership. The next fragment adds
schema statements so we can derive consequences from the edges.
-/
end LogicDsl.G1
