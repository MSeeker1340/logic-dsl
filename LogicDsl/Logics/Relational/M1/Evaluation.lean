import LogicDsl.Logics.Relational.Q1.Evaluation
import LogicDsl.Logics.Relational.R1.Evaluation
import LogicDsl.Logics.Relational.M1.AbstractSyntax

set_option doc.verso true

/-!
To check whether a candidate satisfies a sentence, we need its domain
as well as its relations. A quantifier ranges over every object in that
domain, including an object that occurs in no tuple. At a membership
test the current variable assignment supplies the tuple, and R1
evaluates the expression that we test it against.

Consider a candidate with Alice as its only object. The sentence
`Person("alice")` requires {lit}`Person` to contain Alice. For
`∀ p, Person(p) → p ∈ Employed` we try {lit}`p` equal to Alice. Its
premise holds, so the projection of {lit}`Works` must contain Alice.
The only possible employment tuple is Alice paired with herself. If we
also require `∀ p, ¬ Works(p, p)`, including that tuple violates the ban
on self-employment. Omitting it leaves Alice unemployed. A larger domain
can supply a different employer.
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
