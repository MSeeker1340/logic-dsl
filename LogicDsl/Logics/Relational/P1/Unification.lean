import LogicDsl.Logics.Relational.P1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Unification processes pairs of terms that must become equal. A new
binding rewrites the previous bindings so each right-hand side stays
fully substituted. The occurs-check rules out equations such as
`x = cons(x, nil())`, which have no solution among finite terms.
-/

namespace LogicDsl.P1

/-- Scope zero belongs to the query. Each clause application along a branch uses a fresh scope. -/
structure Variable where
  scope : Nat
  name : String
  deriving BEq, Repr

/-- A substitution whose right-hand sides contain no variables in its domain. -/
structure Substitution where
  private mk ::
  private bindings : List (Variable × Term Variable)
  deriving Repr

def Substitution.empty : Substitution :=
  ⟨[]⟩

/-- Look up a variable, keeping it in the result if it has no binding. -/
def Substitution.resolve (substitution : Substitution) (id : Variable) : Term Variable :=
  (substitution.bindings.lookup id).getD (.variable id)

def Substitution.apply (substitution : Substitution) (term : Term Variable) : Term Variable :=
  term.substitute substitution.resolve

/-- Both the variable and the replacement have already had the current substitution applied. -/
private def Substitution.bind (substitution : Substitution) (id : Variable)
    (value : Term Variable) : Option Substitution := do
  if let .variable other := value then
    if id == other then
      return substitution
  if value.variables.contains id then
    none
  else
    let single : Substitution := ⟨[(id, value)]⟩
    let updated := substitution.bindings.map fun (key, term) => (key, single.apply term)
    return ⟨(id, value) :: updated⟩

/-- Solve the equations while extending the bindings already in force. -/
partial def unify (substitution : Substitution) (equations : List (Term Variable × Term Variable)) :
    Option Substitution := do
  let (left, right) :: rest := equations
    | return substitution
  match substitution.apply left, substitution.apply right with
  | .variable id, value | value, .variable id =>
    unify (← substitution.bind id value) rest
  | .literal a, .literal b =>
    if a == b then unify substitution rest else none
  | .constructor f args, .constructor g others =>
    if f == g && args.length == others.length then
      unify substitution (args.zip others ++ rest)
    else
      none
  | _, _ => none

/-- Unify the arguments of two atoms with the same predicate and arity. -/
def unifyAtoms (substitution : Substitution) (goal head : Atom Variable) : Option Substitution :=
  if goal.predicate == head.predicate && goal.arguments.length == head.arguments.length then
    unify substitution (goal.arguments.zip head.arguments)
  else
    none

namespace Examples

#eval do
  let x : Variable := ⟨0, "x"⟩
  let y : Variable := ⟨1, "y"⟩
  let equations := [(Term.variable x, Term.variable y), (.variable y, .literal "alice")]
  let substitution ← unify .empty equations
  return (substitution.resolve x, substitution.resolve y)
-- some (LogicDsl.P1.Term.literal "alice", LogicDsl.P1.Term.literal "alice")

#eval
  let x : Variable := ⟨0, "x"⟩
  let t : Variable := ⟨1, "t"⟩
  let equations := [(Term.variable x, Term.variable t), (.variable t, .constructor "box" [.variable x])]
  (unify .empty equations).isNone
-- true

end Examples

end LogicDsl.P1
