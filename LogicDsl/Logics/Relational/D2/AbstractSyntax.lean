import LogicDsl.Logics.Relational.D1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A D2 rule also lists the atoms whose absence it requires.
Its positive premises still supply the assignment used throughout the rule.
-/

namespace LogicDsl.D2

/-- A positive rule with a separate list of negated premises. -/
structure Rule extends D1.Rule where
  negative : List Q1.Atom
  deriving Repr

end LogicDsl.D2
