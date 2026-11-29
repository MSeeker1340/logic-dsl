set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A constructor application is a term whose arguments can contain further
terms. A clause asserts its head whenever all of its premises hold.
-/

namespace LogicDsl.P1

/-- A finite term with variable identifiers of type `α`. -/
inductive Term (α : Type) where
  | variable (id : α)
  | literal (value : String)
  | constructor (name : String) (arguments : List (Term α))
  deriving Repr

/-- Replace every variable in the term, leaving literals and constructor names in place. -/
def Term.substitute (term : Term α) (replace : α → Term β) : Term β :=
  match term with
  | .variable id => replace id
  | .literal value => .literal value
  | .constructor name arguments =>
    .constructor name (arguments.map (·.substitute replace))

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

def Atom.substitute (atom : Atom α) (replace : α → Term β) : Atom β :=
  { predicate := atom.predicate, arguments := atom.arguments.map (·.substitute replace) }

/-- A definite Horn clause. Variable names are local to one clause.
An empty list of premises makes the clause a fact. -/
structure Clause where
  premises : List (Atom String)
  head : Atom String
  deriving Repr

end LogicDsl.P1
