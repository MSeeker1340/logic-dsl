import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.R1.AbstractSyntax

set_option doc.verso true

/-!
A constraint describes a condition that the relations must satisfy.
This lets us use the algebra even when the primitive tuples are
unknown. A model supplies a domain of objects and relations over that
domain that make all the constraints true. Each definition still
determines its result from its operands.

Keep the projection that defines employment from {lit}`Works`. This
time leave the workplaces unspecified and require Alice to be a person
and every person to be employed. For Alice to appear in the projection,
the model needs at least one employment tuple for her.
To express the requirement we need both a term
for the person and a way to test membership in a relation computed by
an R1 expression.

A formula can refer to a variable. A sentence is a formula with every
variable bound. Quantifiers bind a variable to an object of the domain,
so we reuse Q1 terms for variables and quoted names. The connectives
combine tests into larger constraints.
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
A model must have room for the distinct objects named in a sentence. A
name may occur on either side of a membership test, including inside a
selection in its relation expression. We collect both sources when
visiting a membership node.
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
