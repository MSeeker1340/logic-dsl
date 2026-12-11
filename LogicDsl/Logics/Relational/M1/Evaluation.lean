import LogicDsl.Logics.Relational.Q1.Evaluation
import LogicDsl.Logics.Relational.R1.Evaluation
import LogicDsl.Logics.Relational.M1.AbstractSyntax

set_option doc.verso true

/-!
Satisfaction tells us when a sentence holds in a candidate
interpretation. The relations tell us which tuples belong. We must also
know which objects the quantifiers range over. Q1 searched for witnesses
among the names occurring in recorded facts. Here an interpretation may
contain an object that appears in no tuple at all. A universal claim
must still be tested on it. The model therefore carries a domain
alongside the interpreted relations.

In M1 every position draws its values from one shared domain. The labels
person and org identify positions. Whether an object belongs to Person
is itself a question about the chosen relation. Try the employment
constraints on a domain with just Alice. The ground assertion forces
Alice into Person. The universal employment sentence then asks whether
Alice belongs to the projection of Works. If Works is empty, that test
fails. If Works contains a tuple, both its entries must be Alice, since
there is no other object. This choice satisfies the employment
requirement. Add a further requirement that nobody works for themselves.
It excludes exactly the tuple that could supply Alice's employer. We
have now ruled out every interpretation on this domain.
-/

namespace LogicDsl.M1

structure Model where
  domain : List String
  relations : R1.Instance

/-!
The assignment connects this reasoning to the syntax tree. At the
universal binder, insert Alice for p. In the premise this produces the
unary tuple containing Alice. In the conclusion the same assignment
produces the same tuple, but we look for it in a *different* relation,
the projection of Works. Membership therefore evaluates the tuple's
terms under the assignment and the relation expression under the
interpretation. Only then does it compare their results.

For an existential claim we need one successful choice from the domain.
For a universal claim every choice must pass. Extending the assignment
in each recursive call lets different choices be tested against the same
relations. This keeps the two kinds of choice distinct. Evaluating a
binder varies an object in a fixed interpretation, while finding a model
will vary the interpretation itself.
-/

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

/-!
Consider adding a second object and making Alice work for it. When p
takes that object as its value, the employment implication will have a
false premise if only Alice is a person. The ban on self-employment
still has to pass for both objects. With a single tuple from Alice to
the other object, it does. We have described a satisfying interpretation
by hand. To discover one mechanically we need a way to enumerate
possible interpretations and a stopping condition when all the choices
fail.
-/

end LogicDsl.M1
