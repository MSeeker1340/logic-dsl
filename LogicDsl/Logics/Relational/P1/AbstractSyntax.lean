set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A finite term describes the structure of a value, possibly leaving parts
of it open. In `cons(x, t)`, the constructor name tells us how the value
was built, and the two arguments tell us where to find its head and
tail. Each argument can itself be a term. In
`cons("alice", cons("bob", nil()))` the second argument contains another
application, and `nil()` ends the list with a constructor that takes no
arguments.

What must we keep at a variable occurrence? While reading a clause, the
name `"x"` suffices to connect its occurrences. When we use that clause
twice in a proof, each use needs its own choice of value. The parameter
`α` in `Term α` lets us change how we identify variables while keeping
the same constructors and literals.
-/

namespace LogicDsl.P1

/-- A finite term with variable identifiers of type `α`. -/
inductive Term (α : Type) where
  | variable (id : α)
  | literal (value : String)
  | constructor (name : String) (arguments : List (Term α))
  deriving Repr

/-!
A substitution tells us what term to put at each variable. If we replace
`x` by `"alice"` in `cons(x, t)`, we keep the `cons` and its argument
order and leave `t` as a variable. Only a variable leaf asks the
replacement function for a new term. This is the operation we call
`bind` for the term monad. Its `pure` wraps a variable identifier in a
term.
-/

/-- Replace every variable, optionally changing its identifier type,
while leaving literals and constructor names in place. P1 uses this to
turn source names into fresh scoped identities during search. -/
def Term.substitute (term : Term α) (replace : α → Term β) : Term β :=
  match term with
  | .variable id => replace id
  | .literal value => .literal value
  | .constructor name arguments =>
    .constructor name (arguments.map (·.substitute replace))

instance : Monad Term where
  pure := Term.variable
  bind := Term.substitute

/-!
For `cons(x, cons(x, t))`, collecting variable occurrences gives
`[x, x, t]`. Later we will ask whether a proposed replacement for `x`
still contains `x`. The traversal below reaches occurrences at any
depth.
-/

/-- List variable occurrences in left-to-right order. -/
def Term.variables (term : Term α) : List α :=
  match term with
  | .variable id => [id]
  | .literal _ => []
  | .constructor _ arguments => arguments.flatMap Term.variables

/-!
An atom makes a claim about terms. In `Member(x, cons(x, t))`, the
predicate is `Member` and its arguments are the two trees we will
compare with a membership goal. Substitution visits both trees, so a
choice for `x` reaches both occurrences. A clause keeps its conclusion
in `head`. The first membership clause has an empty list of premises.
The recursive clause has one premise, membership in the tail.
-/

/-- A predicate applied to terms in its declared argument order. -/
structure Atom (α : Type) where
  predicate : String
  arguments : List (Term α)
  deriving Repr

/-!
In the `do` block below, `let id ← term` uses the `bind` we just
defined. It runs `replace id` at each variable leaf of an argument,
rebuilding the enclosing term.
-/

/--
Substitute an atom's terms, allowing its variable identifier type to
change.
-/
def Atom.substitute (atom : Atom α) (replace : α → Term β) : Atom β :=
  let arguments := atom.arguments.map fun term => do
    let id ← term
    replace id
  { predicate := atom.predicate, arguments }

/-!
The written prefix declares the variables. Once we have checked their
occurrences against that prefix, we can store just the head and
premises. Every variable name in them belongs to this clause, and an
unused binder leaves no occurrence to store.
-/

/-- A definite Horn clause. Variable names are local to one clause.
An empty list of premises makes the clause a fact. -/
structure Clause where
  premises : List (Atom String)
  head : Atom String
  deriving Repr

/-!
Replacing variables twice raises a question we will meet in proof
search. Suppose the first replacement sends `x` to `y` and the second
sends `y` to `"alice"`. We can walk the original term twice, or first
work out what the two replacements together do to each variable and walk
the term once. The associativity law says these give the same tree. The
identity law says that replacing each variable with itself preserves the
tree.

Lean generates `Term.substitute.induct` from the recursion in
`substitute`. At a constructor it gives an induction hypothesis for each
argument. Applying those equalities across the argument list proves the
equality for the whole constructor. These laws justify using ordinary
monadic composition for successive replacements.
-/

private theorem substitute_variable (term : Term α) : term.substitute
    Term.variable = term := by
  induction term using Term.substitute.induct with
  | case1 _ => simp only [Term.substitute]
  | case2 _ => simp only [Term.substitute]
  | case3 _ arguments ih =>
    simp only [Term.substitute, Term.constructor.injEq, true_and]
    calc
      _ = arguments.map id := List.map_congr_left ih
      _ = arguments := List.map_id _

private theorem substitute_assoc (term : Term α) (first : α → Term β)
    (second : β → Term γ) :
    (term.substitute first).substitute second =
      term.substitute (fun id => (first id).substitute second) := by
  induction term using Term.substitute.induct with
  | case1 _ => simp only [Term.substitute]
  | case2 _ => simp only [Term.substitute]
  | case3 _ _ ih =>
    simp only [Term.substitute, List.map_map, Term.constructor.injEq,
      true_and]
    exact List.map_congr_left ih

/-!
The three obligations below say that substituting variables by
themselves preserves a term, substituting into a single variable returns
its replacement, and successive substitutions compose. The middle
equality follows from the variable case of `substitute`.
-/

instance : LawfulMonad Term := by
  refine LawfulMonad.mk' Term ?_ ?_ ?_
  · exact substitute_variable
  · intro _ _ id replace
    change (Term.variable id).substitute replace = replace id
    simp only [Term.substitute]
  · exact substitute_assoc

end LogicDsl.P1
