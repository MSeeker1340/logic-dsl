import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.R1.AbstractSyntax

set_option doc.verso true

/-!
A constraint lets us specify something that must hold of relations while
leaving some of their tuples open. This gives relation algebra a second
use. So far an interpretation supplied the primitive tuples, and each
expression computed a relation from them. Suppose we have requirements
about the *result* of a construction. We would like to discover whether
the primitive relations can be chosen so that the result has the
required members. A choice of domain and relations that satisfies all
the requirements is a *model*.

Keep the definition of employed people as the projection of employment
onto its person position. Leave the employment facts open. Require that
Alice is a person and that every person is employed. What does this
already tell us about employment? For Alice to occur in the projection,
some employment tuple must have Alice first. A model must supply an
employer, though the requirements so far leave its identity open. The
meaning of projection does the work here, just as it did when we proved
its membership rule.

To express these requirements we need two sorts of expression. An R1
expression denotes a relation. A formula makes a claim that can be true
or false. Membership connects them by asking whether the values of some
terms form a tuple of a given relation expression. A claim about a
particular person can use a quoted name. A claim about every person must
bind a variable and test membership with that variable in scope.
Implication expresses the condition on that variable. If the chosen
object is a person, it must occur in the projection. To forbid
self-employment, use the same variable in both positions of Works and
negate the resulting test. Equality lets us compare two terms directly,
while conjunction and disjunction let us require both claims or allow
either.

A formula in which every variable occurrence has a binder is called a
sentence. A sentence can be tested in a candidate model without asking
the user to supply any variable values.
-/

namespace LogicDsl.M1

inductive Formula where
  | member (arguments : List Q1.Term) (relation : R1.Expr)
  | equal (left right : Q1.Term)
  | neg (body : Formula)
  | conj (left right : Formula)
  | disj (left right : Formula)
  | implies (premise conclusion : Formula)
  | exists (binder : String) (body : Formula)
  | forall (binder : String) (body : Formula)
  deriving Repr

/-!
This representation makes a named atom a special case of membership. Its
relation expression can simply be a name. Equality compares individual
terms, and each connective combines formulas. Keeping the binder in a
quantified formula records where an assignment will gain a value for its
variable.

A candidate domain must include the objects we have explicitly named.
Finding all of them takes a little care. A membership test can mention
one object in its tuple and another inside a selection in the relation
being tested. The membership branch therefore collects constants from
the terms *and* from the R1 expression. A bound variable names a place
in an assignment. Its quantifier supplies a value when
we test the formula in a candidate model.
-/

/-- Literal names that must have a place in the domain. -/
def Formula.constants : Formula → List String
  | .member arguments relation => arguments.filterMap literal ++
    relation.constants
  | .equal left right => [left, right].filterMap literal
  | .neg body | .exists _ body | .forall _ body => body.constants
  | .conj left right | .disj left right | .implies left right =>
    left.constants ++ right.constants
where
  literal : Q1.Term → Option String
    | .constant name => some name
    | .variable _ => none

end LogicDsl.M1
