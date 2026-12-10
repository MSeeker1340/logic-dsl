import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import LogicDsl.Logics.Relational.R1.AbstractSyntax

set_option doc.verso true

/-!
A sentence can test membership in a computed relation. Its quantifiers
bind individual atoms of the model's domain.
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
