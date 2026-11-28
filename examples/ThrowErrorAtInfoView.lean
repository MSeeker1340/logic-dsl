import LogicDsl.Logics.Relational.F0.Elaboration

/-!
This file intentionally fails with `relation 'Works' is already declared`.
After `lake build`, open it in the project's Lean workspace and place the
cursor on `#eval` to see the diagnostic in InfoView. From the project root,
`lake env lean examples/ThrowErrorAtInfoView.lean` reports the same error.
This file is outside Lake's default build targets.
-/

open Lean LogicDsl.F0

#eval show CoreM Context from do
  let declaration ← `(f0Decl| def Works(person, org))
  let context ← elabDeclaration {} declaration
  elabDeclaration context declaration
