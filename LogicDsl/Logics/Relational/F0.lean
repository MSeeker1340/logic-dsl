import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.F0.Database

/-!
# A language for recording facts

1. [Build signatures, ground atoms, and their declaration context.](./F0/AbstractSyntax.lean)
2. [Give declarations and atoms a readable written form.](./F0/Grammar.lean)
3. [Read a parsed declaration or atom in context.](./F0/Elaboration.lean)
4. [Check and record facts, and prove the insertion law.](./F0/Database.lean)

Read the sections in order, then try the calculation below. Declaring
`Works` makes Alice's employment atom admissible. What answers will we get
if we check it twice, recording it between the two checks?
-/

namespace LogicDsl.F0.Examples

#eval show Lean.CoreM (Bool × Bool) from do
  let declaration ← `(f0Item| def Works(person, org))
  let context ← elabDeclaration {} declaration
  let source ← `(f0Atom| Works("alice", "lab"))
  let atom ← elabAtom context source
  let before : Database := {}
  let after := before.insert atom
  return (before.contains atom, after.contains atom)
-- Expected output: (false, true)

end LogicDsl.F0.Examples
