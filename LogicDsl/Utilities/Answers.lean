namespace LogicDsl.Utilities

/--
Format labeled rows whose values are already written in the output
language.
-/
def formatRenderedAssignments (labels : List String) (rows : List (List
    String)) : String :=
  let assignments := rows.map fun row =>
    let fields := (labels.zip row).map fun (label, value) =>
      label ++ ": " ++ value
    "{" ++ String.intercalate ", " fields ++ "}"
  "[" ++ String.intercalate ", " assignments ++ "]"

/--
The formatted answers in lexicographic order, with values labeled in
header order.
-/
def formatAssignments (labels : List String) (rows : List (List String))
    : String :=
  formatRenderedAssignments labels (rows.mergeSort.map (·.map reprStr))

end LogicDsl.Utilities
