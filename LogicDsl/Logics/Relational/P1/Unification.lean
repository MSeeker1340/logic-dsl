import LogicDsl.Logics.Relational.P1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
To use a clause on a goal, search has to make the clause head match the
goal. Suppose the goal is `P(pair(x, x))` and the head is
`P(pair(x, "alice"))`, each with its own variable spelled `x`. The
predicate and argument count already agree, so `unifyAtoms` asks us to
make the two `pair` terms equal. *Unification* looks for replacements
for variables that make all such equations hold together. In this goal,
the same replacement for `x` has to work in both argument positions.
-/

namespace LogicDsl.P1

/-!
A replacement must identify which `x` it refers to. `Variable` pairs a
written name with a scope number. The query uses `0`, and successive
clause applications along a branch use `1`, `2`, `3`, and so on. Each
application uses its number throughout the head and premises. Applying
the same recursive clause again gives its variables a fresh number.
Sibling branches can reuse numbers because each has its own search state
and substitution.
-/

/-- Scope zero belongs to the query. Each clause application along a branch uses a fresh scope. -/
structure Variable where
  scope : Nat
  name : String
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-!
In `Term α`, `α` specifies the type of variable identifiers. A stored
clause uses `Atom String` for its head and each premise. Their arguments
have type `Term String`, so `.variable "x"` carries the written name.
`SearchState.resolve`
calls `Atom.substitute` with a function of the form
`fun name => .variable ⟨scope, name⟩`. `Term.substitute` applies that
function throughout each argument, giving search `Term Variable` values.
For the example, write `x₀` for the query's `⟨0, "x"⟩` and `x₁` for the
first clause application's `⟨1, "x"⟩`. We now have the equation
`pair(x₀, x₀) = pair(x₁, "alice")`.

The solver collects *bindings* as it works. A binding such as `x₀ ↦ x₁`
says to replace the variable `x₀` with the term consisting of the variable
`x₁`. A *substitution* is the partial solution made up of those bindings.
Each entry pairs a `Variable` with a `Term Variable`, so even variables
inside a compound replacement carry their scopes. The *domain* is the
set of variables that have entries. Stored replacements can refer only
to variables outside that domain.

`empty` starts with no entries. The invariant lets `resolve` retrieve a
replacement in one lookup, using the original variable when its key is
absent. `apply` passes `resolve` to `Term.substitute` to perform that
lookup throughout a term, including inside constructor arguments.
-/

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

/-!
A new binding may concern a variable that occurs in an older replacement.
To keep the invariant, `bind` passes `replaceVariable` to `Term.substitute`
on every stored value before adding the new entry.
The loop supplies a replacement whose variables are all still unbound,
and checks that it leaves out the variable about to be bound. The new
term can then replace that variable throughout the older entries.
-/

private def replaceVariable (id : Variable) (value : Term Variable) (other : Variable) :
    Term Variable :=
  if other == id then value else .variable other

/-- Add a noncyclic binding to the substitution and update its previous bindings. -/
private def Substitution.bind (substitution : Substitution) (id : Variable)
    (value : Term Variable) : Substitution :=
  let updated := substitution.bindings.map fun (key, term) =>
    (key, term.substitute (replaceVariable id value))
  ⟨(id, value) :: updated⟩

/-!
# Solving the pending equations

`unifyPending` carries two pieces of state, the substitution accumulated
so far and the equations that still have to hold. `unify` prepares the
initial equations with `rewriteEquations`, which uses `Term.substitute`
on both sides with the current substitution's `resolve` function. Once
the loop starts, each pending equation already reflects the bindings
made so far.

If the list is empty, the loop returns `some` with the accumulated
substitution. Otherwise it takes the first equation and acts on its two
terms.

- A variable on either side can be bound to the other term. The loop
  drops `x = x` immediately. For any other variable equation, the
  *occurs-check* rejects a proposed replacement that contains that
  variable. For instance, `x = box(x)` would make a finite term equal to
  a box containing that very term. On a successful binding, `bind` updates
  the substitution and `rewriteEquations` applies the one new replacement
  throughout the remaining equations.
- Equal literals discharge the equation. Unequal literals fail.
- For constructor applications with matching names and argument counts,
  `zip` pairs the arguments. The loop puts the resulting equations in
  front of the ones still waiting. A constructor mismatch or a literal
  paired with a constructor fails.

With the empty substitution and `pair(x₀, x₀) = pair(x₁, "alice")`, these
steps produce the following states.

1. Decompose the two `pair` applications. The pending list becomes
   `x₀ = x₁`, followed by `x₀ = "alice"`.
2. Solve `x₀ = x₁` by recording `x₀ ↦ x₁`. In `rewriteEquations`,
   `Term.substitute` replaces the remaining `x₀` with `x₁`, leaving
   `x₁ = "alice"` as the only pending equation.
3. Solve `x₁ = "alice"`. `bind` uses the new replacement in the older
   entry, so both `x₀` and `x₁` now resolve directly to `"alice"`.
   The empty pending list lets the loop return those bindings.
-/

private abbrev Equation := Term Variable × Term Variable

private def equationVariables (equations : List Equation) : List Variable :=
  equations.flatMap fun (left, right) => left.variables ++ right.variables

private def rewriteEquations (replace : Variable → Term Variable) (equations : List Equation) :
    List Equation :=
  equations.map fun (left, right) => (left.substitute replace, right.substitute replace)

private def isSelfEquation (id : Variable) : Term Variable → Bool
  | .variable other => id == other
  | _ => false

/-!
# Why the loop terminates

Decomposition can lengthen the list, and rewriting after a binding can
increase the sizes of its terms. To prove that the loop still finishes,
`termination_by` orders the pending lists by a pair of natural numbers.
The first is the number of distinct variables. The second is the list's
structural size as given by `sizeOf`. In *lexicographic order*, a decrease
in the first number suffices. A step that keeps that number the same
must decrease the second.

The helper lemmas supply evidence for that comparison. The first
component counts `equationVariables` after `eraseDups` removes repeated
occurrences. `nodup_eraseDups` establishes that this list has no duplicates,
using `LawfulBEq` to connect `==` with equality.
-/

private theorem nodup_eraseDups [BEq α] [LawfulBEq α] (items : List α) :
    items.eraseDups.Nodup := by
  match items with
  | [] => simp
  | item :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, nodup_eraseDups _⟩
termination_by items.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-!
For the binding step, `mem_variables_substitute` tracks a variable in a
rewritten term back to the replacement for an original variable.
`mem_variables_rewrite` extends that result to the equation list.
-/

private theorem mem_variables_substitute (term : Term Variable) {replace : Variable → Term Variable}
    {id : Variable} (member : id ∈ (term.substitute replace).variables) :
    ∃ original ∈ term.variables, id ∈ (replace original).variables := by
  match term with
  | .variable original =>
    exact ⟨original, by simp [Term.variables], by simpa [Term.substitute] using member⟩
  | .literal _ => simp [Term.substitute, Term.variables] at member
  | .constructor name args =>
    simp only [Term.substitute, Term.variables, List.flatMap_map, List.mem_flatMap] at member ⊢
    obtain ⟨argument, inArgs, inResult⟩ := member
    obtain ⟨original, inArgument, inReplacement⟩ := mem_variables_substitute argument inResult
    exact ⟨original, ⟨argument, inArgs, inArgument⟩, inReplacement⟩
termination_by sizeOf term
decreasing_by
  have smaller := List.sizeOf_lt_of_mem inArgs
  simp only [Term.constructor.sizeOf_spec]
  omega

private theorem mem_variables_rewrite {equations : List Equation} {replace : Variable → Term Variable}
    {id : Variable} (member : id ∈ equationVariables (rewriteEquations replace equations)) :
    ∃ original ∈ equationVariables equations, id ∈ (replace original).variables := by
  simp only [equationVariables, rewriteEquations, List.flatMap_map, List.mem_flatMap,
    List.mem_append] at member ⊢
  obtain ⟨⟨left, right⟩, inEquations, inResult⟩ := member
  rcases inResult with fromLeft | fromRight
  · obtain ⟨original, inLeft, inReplacement⟩ := mem_variables_substitute left fromLeft
    exact ⟨original, ⟨(left, right), inEquations, .inl inLeft⟩, inReplacement⟩
  · obtain ⟨original, inRight, inReplacement⟩ := mem_variables_substitute right fromRight
    exact ⟨original, ⟨(left, right), inEquations, .inr inRight⟩, inReplacement⟩

/-!
Those lemmas give `bindingVariables_lt` both facts it needs. Every
remaining variable came from the tail or from the replacement term,
which was itself part of the first equation. The variable being bound
disappears because the occurs-check ruled it out of the replacement.
`eraseDups_length_lt_of_missing` turns this loss into a strict decrease
in the count of distinct variables.
-/

private theorem eraseDups_length_lt_of_missing {before after : List Variable} {id : Variable}
    (present : id ∈ before) (removed : id ∉ after) (subset : after ⊆ before) :
    after.eraseDups.length < before.eraseDups.length := by
  have contained : after.eraseDups ⊆ before.eraseDups.erase id := by
    intro other member
    have inAfter := List.mem_eraseDups.mp member
    have distinct : other ≠ id := fun equal => removed (equal ▸ inAfter)
    simpa [List.mem_erase_of_ne distinct] using subset inAfter
  have upper := (nodup_eraseDups after).length_le_of_subset contained
  have present' := List.mem_eraseDups.mpr present
  rw [List.length_erase_of_mem present'] at upper
  have positive := List.length_pos_of_mem present'
  omega

private theorem bindingVariables_lt (id : Variable) (value : Term Variable)
    (rest before : List Equation) (present : id ∈ equationVariables before)
    (valueSubset : value.variables ⊆ equationVariables before)
    (restSubset : equationVariables rest ⊆ equationVariables before)
    (absent : id ∉ value.variables) :
    (equationVariables (rewriteEquations (replaceVariable id value) rest)).eraseDups.length <
      (equationVariables before).eraseDups.length := by
  have retained {other : Variable}
      (member : other ∈ equationVariables (rewriteEquations (replaceVariable id value) rest)) :
      other ∈ equationVariables before ∧ other ≠ id := by
    obtain ⟨original, oldMember, newMember⟩ := mem_variables_rewrite member
    by_cases same : original = id
    · simp [replaceVariable, same] at newMember
      exact ⟨valueSubset newMember, fun equal => absent (equal ▸ newMember)⟩
    · simp [replaceVariable, same, Term.variables] at newMember
      subst other
      exact ⟨restSubset oldMember, same⟩
  exact eraseDups_length_lt_of_missing present (fun member => (retained member).2 rfl)
    (fun {_} member => (retained member).1)

/-!
The other recursive calls discard a solved equation or decompose
constructors. The tail and decomposition subset lemmas show that these
operations retain only variables from the original equations. Discarding
removes a list entry. For decomposition, `sizeOf_zip_append_le` bounds
the cost of pairing and adding the arguments to the list, so removing
the enclosing constructors makes the list's structural size smaller.
`equationMeasure_lt_of_subset` gives the lexicographic decrease from
these two facts.
-/

private theorem sizeOf_zip_append_le (left right : List (Term Variable)) (rest : List Equation) :
    sizeOf (left.zip right ++ rest) ≤ sizeOf left + sizeOf right + sizeOf rest := by
  induction left generalizing right with
  | nil => simp
  | cons leftHead leftTail ih =>
    cases right with
    | nil => simp
    | cons rightHead rightTail =>
      have bound := ih rightTail
      simp only [List.zip_cons_cons, List.cons_append, List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      omega

private theorem equationMeasure_lt_of_subset {after before : List Equation}
    (subset : equationVariables after ⊆ equationVariables before)
    (smaller : sizeOf after < sizeOf before) :
    Prod.Lex (· < ·) (· < ·) ((equationVariables after).eraseDups.length, sizeOf after)
      ((equationVariables before).eraseDups.length, sizeOf before) := by
  have contained : (equationVariables after).eraseDups ⊆ (equationVariables before).eraseDups := by
    intro id member
    exact List.mem_eraseDups.mpr (subset (List.mem_eraseDups.mp member))
  have lengthBound := (nodup_eraseDups (equationVariables after)).length_le_of_subset contained
  rcases Nat.lt_or_eq_of_le lengthBound with fewer | same
  · exact Prod.Lex.left _ _ fewer
  · rw [same]
    exact Prod.Lex.right _ smaller

private theorem equationVariables_tail_subset (head : Equation) (rest : List Equation) :
    equationVariables rest ⊆ equationVariables (head :: rest) := by
  simpa only [equationVariables, List.flatMap_cons] using
    List.subset_append_right (head.1.variables ++ head.2.variables) (equationVariables rest)

private theorem equationVariables_decompose_subset (f g : String) (left right : List (Term Variable))
    (rest : List Equation) : equationVariables (left.zip right ++ rest) ⊆
      equationVariables ((Term.constructor f left, Term.constructor g right) :: rest) := by
  intro id member
  simp only [equationVariables, List.flatMap_append, List.mem_append] at member
  rw [equationVariables, List.flatMap_cons, List.mem_append]
  rcases member with paired | inRest
  · obtain ⟨⟨leftTerm, rightTerm⟩, inZip, inPair⟩ := List.mem_flatMap.mp paired
    have sides := List.of_mem_zip inZip
    apply Or.inl
    simp only [List.mem_append, Term.variables, List.mem_flatMap]
    exact (List.mem_append.mp inPair).elim
      (fun fromLeft => .inl ⟨leftTerm, sides.1, fromLeft⟩)
      (fun fromRight => .inr ⟨rightTerm, sides.2, fromRight⟩)
  · exact Or.inr inRest

/-!
# The unification loop in Lean

The named `if` in the binding branch makes the result of the occurs-check
available to the proof. In the branch that adds a binding, `_occurs`
records the variable's absence from the replacement. The corresponding
case in `decreasing_by` passes this fact to `bindingVariables_lt`. The
other two proof strategies handle discarding an equation and decomposing one.
-/

private def unifyPending (substitution : Substitution) (equations : List Equation) :
    Option Substitution :=
  match equations with
  | [] => some substitution
  | (.variable id, value) :: rest
  | (value, .variable id) :: rest =>
    if isSelfEquation id value then unifyPending substitution rest
    else if _occurs : id ∈ value.variables then none
    else
      unifyPending (substitution.bind id value) (rewriteEquations (replaceVariable id value) rest)
  | (.literal a, .literal b) :: rest =>
    if a == b then unifyPending substitution rest else none
  | (.constructor f args, .constructor g others) :: rest =>
    if f == g && args.length == others.length then
      unifyPending substitution (args.zip others ++ rest)
    else
      none
  | _ => none
termination_by ((equationVariables equations).eraseDups.length, sizeOf equations)
decreasing_by
  all_goals
    first
    | exact equationMeasure_lt_of_subset (equationVariables_tail_subset _ _) (by
        simp only [List.cons.sizeOf_spec]
        omega)
    | apply Prod.Lex.left
      refine bindingVariables_lt _ _ _ _ ?_ ?_ (equationVariables_tail_subset _ _) _occurs
      · simp [equationVariables, Term.variables]
      · intro other member
        simp [equationVariables, member]
    | apply equationMeasure_lt_of_subset (equationVariables_decompose_subset _ _ _ _ _)
      have bound := sizeOf_zip_append_le args others rest
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec, Term.constructor.sizeOf_spec]
      omega

/-- Solve the equations while extending the bindings already in force. -/
def unify (substitution : Substitution) (equations : List (Term Variable × Term Variable)) :
    Option Substitution :=
  unifyPending substitution (rewriteEquations substitution.resolve equations)

/-- Unify the arguments of two atoms with the same predicate and arity. -/
def unifyAtoms (substitution : Substitution) (goal head : Atom Variable) : Option Substitution :=
  if goal.predicate == head.predicate && goal.arguments.length == head.arguments.length then
    unify substitution (goal.arguments.zip head.arguments)
  else
    none

namespace Examples

/-!
Here `x` and `y` stand for the two identities from the worked problem.
The equations are written directly, so the example can inspect the
result of looking up each variable.
-/

#eval do
  let x : Variable := ⟨0, "x"⟩
  let y : Variable := ⟨1, "y"⟩
  let equations := [(Term.variable x, Term.variable y), (.variable y, .literal "alice")]
  let substitution ← unify .empty equations
  return (substitution.resolve x, substitution.resolve y)
-- some (LogicDsl.P1.Term.literal "alice", LogicDsl.P1.Term.literal "alice")

/-!
The second example checks a cycle that appears after rewriting. The
binding `x ↦ t` turns the pending equation into `t = box(t)`.
-/

#eval
  let x : Variable := ⟨0, "x"⟩
  let t : Variable := ⟨1, "t"⟩
  let equations := [(Term.variable x, Term.variable t), (.variable t, .constructor "box" [.variable x])]
  (unify .empty equations).isNone
-- true

end Examples

/-!
The proof establishes that this solver returns on every finite input.
Separate correctness theorems would connect its result to the original
equations by showing that a returned substitution solves them and that
the solver finds a most general solution whenever one exists.

A search step uses this solver to expand a goal by a clause. Each
expansion can produce more goals, so the sequence of expansions can
continue indefinitely. Entailment for definite Horn clauses with function
symbols is undecidable in general. P1 caps the number of search states
visited and reports when the budget runs out with states still pending.
-/

end LogicDsl.P1
