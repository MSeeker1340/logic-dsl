import LogicDsl.Logics.Relational.Q1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A D1 rule says to add its head atom whenever all of its premises hold
under one assignment. Its premises form a conjunction of atoms.
-/

namespace LogicDsl.D1

/-- A positive rule with one conclusion. All variable names are local to the rule. -/
structure Rule where
  premises : List Q1.Atom
  head : Q1.Atom
  deriving Repr

end LogicDsl.D1
