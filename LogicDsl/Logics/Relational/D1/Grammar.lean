import LogicDsl.Logics.Relational.Q1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
We can now write the path extension as one implication:

`∀ x y z, Edge(x, y) ∧ Reach(y, z) → Reach(x, z)`

Read the universal prefix as “for every choice of x, y, and z.” Its
scope spans both sides of the arrow. On the left we require all the
atoms under the same assignment. A nonempty sequence separated by ∧
expresses just that, however many premises we use. On the right we
need a single atom. Both positions reuse Q1's atom grammar. A rule
about particular named objects can omit the prefix.
-/

namespace LogicDsl.D1

declare_syntax_cat d1Body
syntax q1Atom : d1Body
syntax q1Atom " ∧ " d1Body : d1Body

declare_syntax_cat d1Rule
syntax ("∀ " ident+ ", ")? d1Body " → " q1Atom : d1Rule

end LogicDsl.D1
