set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A constructor application is a term whose arguments can contain further
terms. A clause asserts its head whenever all of its premises hold.

The parameter `α` supplies the identity used for variables. Elaboration
first uses source names such as `"x"`; proof search gives every use of a
clause a fresh scoped identity. Keeping that identity as a parameter
lets both stages share the same term and atom structures.
-/

namespace LogicDsl.P1

/-- A finite term with variable identifiers of type `α`. -/
inductive Term (α : Type) where
  | variable (id : α)
  | literal (value : String)
  | constructor (name : String) (arguments : List (Term α))
  deriving Repr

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

/-- List variable occurrences in left-to-right order. -/
def Term.variables (term : Term α) : List α :=
  match term with
  | .variable id => [id]
  | .literal _ => []
  | .constructor _ arguments => arguments.flatMap Term.variables

/-- A predicate applied to terms in its declared argument order. -/
structure Atom (α : Type) where
  predicate : String
  arguments : List (Term α)
  deriving Repr

/--
Substitute an atom's terms, allowing its variable identifier type to
change.
-/
def Atom.substitute (atom : Atom α) (replace : α → Term β) : Atom β :=
  let arguments := atom.arguments.map fun term => do
    let id ← term
    replace id
  { predicate := atom.predicate, arguments }

/-- A definite Horn clause. Variable names are local to one clause.
An empty list of premises makes the clause a fact. -/
structure Clause where
  premises : List (Atom String)
  head : Atom String
  deriving Repr

/-!
Lean generates `Term.substitute.induct` from the recursion in
`substitute`. In the constructor case it gives an induction hypothesis
for every argument. The monad law proofs use those hypotheses to compare
the rewritten argument lists.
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

instance : LawfulMonad Term := by
  refine LawfulMonad.mk' Term ?_ ?_ ?_
  · exact substitute_variable
  · intro _ _ id replace
    change (Term.variable id).substitute replace = replace id
    simp only [Term.substitute]
  · exact substitute_assoc

end LogicDsl.P1
