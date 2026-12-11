set_option doc.verso true

/-!
A *validation predicate* states a requirement we can test on the
supplied graph. We want to find anyone assigned to a project who has no
recorded employer. For a given person, the requirement is an
implication. If there is a project they are assigned to, there must be
an organization they work at. A violation is a value of {lit}`person`
for which this implication is false.

We need triple membership for the edges. An endpoint in an atom can name
a node or take its value from a variable. A variable can take a blank
node as its value, as when {lit}`org` is assigned the blank workplace.
We use existential binding for the witnesses and implication to express
when the requirement applies. Conjunction combines requirements. The
predicate keeps its parameters in order so a report can identify the
values that made its body false. The existential witnesses have their
own scope.
-/
namespace LogicDsl.V1

inductive Term where
  | named (name : String)
  | variable (name : String)
  deriving Repr

inductive Formula where
  | atom (subject : Term) (property : String) (object : Term)
  | and (left right : Formula)
  | implies (antecedent consequent : Formula)
  | existsNode (binder : String) (body : Formula)
  deriving Repr

structure Predicate where
  parameters : List String
  body : Formula
  deriving Repr

/-!
The formula records the binder and its body. We need a written form
that lets the reader tell where that body ends.
-/
end LogicDsl.V1
