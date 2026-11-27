namespace LogicDsl.Utilities

/-- The formatted answers in lexicographic order, with values labeled in header order. -/
def formatAssignments (labels : List String) (rows : List (List String)) : String :=
  let assignments := rows.mergeSort.map fun row =>
    let fields := (labels.zip row).map fun (label, value) =>
      label ++ ": " ++ reprStr value
    "{" ++ String.intercalate ", " fields ++ "}"
  "[" ++ String.intercalate ", " assignments ++ "]"

end LogicDsl.Utilities
