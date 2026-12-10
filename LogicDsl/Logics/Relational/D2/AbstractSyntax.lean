import LogicDsl.Logics.Relational.D1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Suppose a reachable destination is allowed whenever it is unblocked.
For a match of Reach(x, z), we must test the absence of Blocked(z). A
path to c may pass through a blocked vertex b because the test
concerns the destination z. The same variable must identify the
endpoint in the positive premise, the negative premise, and the head.

We can extend a D1 rule with a list of atoms whose grounded instances
must be absent. This keeps the existing binder scope and gives the
evaluator the two kinds of premises separately.
-/

namespace LogicDsl.D2

/-- A positive rule with a separate list of negated premises. -/
structure Rule extends D1.Rule where
  negative : List Q1.Atom
  deriving Repr

end LogicDsl.D2
