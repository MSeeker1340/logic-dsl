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
  binders : List String
  premises : List Q1.Atom
  head : Q1.Atom
  deriving Repr

/-- The atoms whose constants contribute to the rule's program domain. -/
def Rule.atoms (rule : Rule) : List Q1.Atom :=
  rule.head :: rule.premises

end LogicDsl.D1
