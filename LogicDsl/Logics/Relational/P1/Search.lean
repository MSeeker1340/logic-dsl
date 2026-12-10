import LogicDsl.Logics.Relational.P1.Unification

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Expand the leftmost goal by unifying it with a fresh instance of a
clause head. Its premises go in front of the remaining goals. Visit
the resulting branches depth first, in clause order.
-/

namespace LogicDsl.P1

/-- One successful branch, with values in query output order and clause
numbers in application order. Clause numbering starts at one and counts
facts and rules. -/
structure Answer where
  values : List (Term Variable)
  clauses : List Nat
  deriving Repr

/--
The answers seen so far and whether further branches remained at the
budget limit.
-/
structure SearchResult where
  answers : List Answer
  limitReached : Bool
  deriving Repr

private structure SearchState where
  goals : List (Atom Variable)
  substitution : Substitution := .empty
  nextScope : Nat := 1
  clausesRev : List Nat := []

private def SearchState.resolve (state : SearchState) (goal : Atom
    Variable)
    (remaining : List (Atom Variable)) (number : Nat) (clause : Clause)
      : Option SearchState := do
  let fresh := fun name => Term.variable (Variable.mk state.nextScope
    name)
  let head := clause.head.substitute fresh
  let substitution ← unifyAtoms state.substitution goal head
  let premises := clause.premises.map (·.substitute fresh)
  return {
    goals := premises ++ remaining
    substitution
    nextScope := state.nextScope + 1
    clausesRev := number :: state.clausesRev
  }

private def visit (program : List (Clause × Nat)) (outputs : List
    Variable) (budget : Nat)
    (frontier : List SearchState) (answersRev : List Answer) :
      SearchResult :=
  match frontier, budget with
  | [], _ => ⟨answersRev.reverse, false⟩
  | _ :: _, 0 => ⟨answersRev.reverse, true⟩
  | state :: pending, budget + 1 =>
    match state.goals with
    | [] =>
      let answer := ⟨outputs.map state.substitution,
        state.clausesRev.reverse⟩
      visit program outputs budget pending (answer :: answersRev)
    | goal :: remaining =>
      let branches := program.filterMap fun (clause, number) =>
        state.resolve goal remaining number clause
      visit program outputs budget (branches ++ pending) answersRev

/-- Search for proofs of a conjunction. Each visit, including a
successful empty goal list, costs one unit. One visit may try several
clause heads.
-/
def search (clauses : List Clause) (goals : List (Atom String))
    (outputs : List String) (budget : Nat) : SearchResult :=
  let queryGoals := goals.map (·.substitute fun name =>
    .variable ⟨0, name⟩)
  let queryOutputs := outputs.map (Variable.mk 0)
  visit (clauses.zipIdx 1) queryOutputs budget [{ goals :=
    queryGoals }] []

def defaultBudget : Nat := 1000

/--
Search one named predicate with a fresh query variable for every output
label.
-/
def query (clauses : List Clause) (predicate : String) (labels : List
    String)
    (budget : Nat := defaultBudget) : SearchResult :=
  search clauses [⟨predicate, labels.map Term.variable⟩] labels budget

namespace Examples

#eval
  let loop : Atom String := ⟨"Ready", []⟩
  let rule : Clause := ⟨[loop], loop⟩
  let fact : Clause := ⟨[], loop⟩
  let first := query [rule, fact] "Ready" [] 3
  let second := query [fact, rule] "Ready" [] 3
  (first.answers.map Answer.clauses, second.answers.map Answer.clauses,
    first.limitReached && second.limitReached)

end Examples

end LogicDsl.P1
