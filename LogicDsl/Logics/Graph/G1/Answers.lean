import LogicDsl.Logics.Graph.G1.AbstractSyntax
import LogicDsl.Utilities.Answers

set_option doc.verso true

namespace LogicDsl.G1

def Node.render : Node → String
  | .named name => reprStr name
  | .blank handle => "_:" ++ handle

def formatAnswers (labels : List String) (rows : List (List Node)) :
    String :=
  Utilities.formatRenderedAssignments labels (rows.map (·.map
    Node.render)).mergeSort

end LogicDsl.G1
