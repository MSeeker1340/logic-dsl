import LogicDsl.Logics.Relational.P1.Unification

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Proof search builds a proof one clause at a time. Our membership goal
fits two heads. Taking the first clause gives Alice with no premises
left. Taking the recursive clause leaves membership in the tail to
prove. We need to keep that second possibility available while finishing
the first proof.

Each successful branch gives an answer. Alongside the values we keep the
clause numbers in proof order. In document order, the head membership
fact is clause 1 and recursive membership is clause 2. Clause 3 is
`∀ x, Member(x, cons("alice", cons("bob", nil()))) → Listed(x)`. Start
with the goal `Listed(who)`. Only clause 3 has that predicate in its
head, so either proof must start there. Alice’s proof uses 3 then 1.
Which clause after 3 lets us reach Bob?
-/

namespace LogicDsl.P1

/-- One successful branch, with values in query output order and clause
numbers in application order. Clause numbering starts at one and counts
facts and rules. -/
structure Answer where
  values : List (Term Variable)
  clauses : List Nat
  deriving Repr

/-!
A rule can lead straight back to the same goal. To make a query finish
even then, we limit how many states it can visit. A state represents
one branch at a particular stage of the proof. Alongside the proofs
found so far, the result records whether any states were left waiting
when the budget ran out.
-/

/--
The answers seen so far and whether further branches remained at the
budget limit.
-/
structure SearchResult where
  answers : List Answer
  limitReached : Bool
  deriving Repr

/-!
A branch still in progress needs its outstanding goals and the
substitution shared by those goals. To try a clause on the first goal,
we give its variables a fresh scope and unify its head with the goal.
The premises use that very same scope. Choosing clause 2 binds its tail
variable to the list starting with Bob, so its premise asks about
membership in that shorter list. Choosing clause 1 there finishes Bob’s
proof with the path 3, 2, 1. Reusing a clause farther down a branch
likewise gets fresh variables.
-/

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

/-!
We put the new premises before the other outstanding goals. Both will
use the updated substitution at their next match. Prepending each clause
number is inexpensive, so the path is stored in reverse until a
successful visit reverses it for the answer.

The frontier holds branches waiting for a visit. We put the alternatives
for the current goal at the front, in clause order. Their own children
will therefore be visited before older waiting branches. This is
depth-first search. On a visit with no goals left, we read the query
variables from the substitution and save the answer, even if another
proof has already given the same values.

A rule can ask for its own head again, so visits need a budget. Each
state costs one visit, including a successful state. An empty frontier
means the search is complete even if the budget has just reached zero.
-/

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

/-!
Does clause order affect which proofs we see with three visits? Here the
rule for `Ready` asks for `Ready` again, and the fact proves it
immediately. Put the rule first and each visit puts another recursive
branch ahead of the waiting facts. Put the fact first and the second
visit reaches an empty goal list. The example returns the clause paths
from both searches and asks whether both still had work waiting.
-/

#eval
  let loop : Atom String := ⟨"Ready", []⟩
  let rule : Clause := ⟨[loop], loop⟩
  let fact : Clause := ⟨[], loop⟩
  let first := query [rule, fact] "Ready" [] 3
  let second := query [fact, rule] "Ready" [] 3
  (first.answers.map Answer.clauses, second.answers.map Answer.clauses,
    first.limitReached && second.limitReached)

/-!
The single path in the second result uses clause 1, the fact in that
ordering. The third visit there expands the recursive alternative. Both
searches have reached the same budget, yet only one has visited a
successful state. We can now read a limited query over the list program
with the same accounting.
-/

end Examples

end LogicDsl.P1
