import LogicDsl.Logics.Relational.Q1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Suppose we record the edges of a directed graph. We want Reach to
contain every pair connected by a path of one or more edges. Two rules
suffice. First, each edge gives a path. Second, if an edge leads from
x to y and a path leads from y to z, then there is a path from x to z.
The second rule is recursive because its conclusion can serve as a
premise for the same rule.

What has to survive in the representation? The endpoint of the edge
and the start of the path must coincide. Q1 atoms already express that
constraint by using the same variable y in both places. A rule keeps
the atoms we must match (its premises), the atom we may conclude (its
head), and the names bound across them. Each bound variable ranges
over the finite set of names in the asserted facts and constants in
all rule atoms visible at the request. For example, a rule with "a" in
its head can derive a fact about a even if no input tuple mentions it.
Rule.atoms collects both ends of the implication when determining the
domain.
-/

namespace LogicDsl.D1

/--
A positive rule with one conclusion. All variable names are local to the
rule.
-/
structure Rule where
  binders : List String
  premises : List Q1.Atom
  head : Q1.Atom
  deriving Repr

/--
The atoms whose constants contribute to the rule's program domain.
-/
def Rule.atoms (rule : Rule) : List Q1.Atom :=
  rule.head :: rule.premises

end LogicDsl.D1
