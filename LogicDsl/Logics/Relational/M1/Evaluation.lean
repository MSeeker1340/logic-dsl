import LogicDsl.Logics.Relational.Q1.Evaluation
import LogicDsl.Logics.Relational.R1.Evaluation
import LogicDsl.Logics.Relational.M1.AbstractSyntax

set_option doc.verso true

/-!
A model gives each primitive relation a set of tuples over one common
domain. The derived relations follow from those tuples by R1 evaluation.
-/

namespace LogicDsl.M1

structure Model where
  domain : List String
  relations : R1.Instance

/--
Truth of a formula in one candidate model under a variable assignment.
-/
def Formula.eval (model : Model) (assignment : Q1.Assignment) : Formula
    → Bool
  | .member terms relation =>
    match terms.mapM (Q1.Term.value assignment) with
    | some tuple => (relation.eval model.relations).contains tuple
    | none => false
  | .equal left right =>
    match left.value assignment, right.value assignment with
    | some lhs, some rhs => lhs == rhs
    | _, _ => false
  | .neg body => !body.eval model assignment
  | .conj left right => left.eval model assignment && right.eval model
    assignment
  | .disj left right => left.eval model assignment || right.eval model
    assignment
  | .implies premise conclusion => !premise.eval model assignment ||
    conclusion.eval model assignment
  | .exists binder body =>
    model.domain.any fun atom => body.eval model (assignment.insert
      binder atom)
  | .forall binder body =>
    model.domain.all fun atom => body.eval model (assignment.insert
      binder atom)

end LogicDsl.M1
