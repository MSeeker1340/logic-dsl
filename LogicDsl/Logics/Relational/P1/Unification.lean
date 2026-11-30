import LogicDsl.Logics.Relational.P1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
`#query Listed` starts by asking for a proof of `Listed(element)`, with
`element` standing for the answer. The atom search is trying to prove is
its *goal*. Search tries a clause by matching its head against the goal.
A successful match lets search go on to the clause's premises.

Take the list membership example with just `"alice"` in the list. The
`Listed` rule leads to the goal `Member(x, cons("alice", nil()))`. The
first membership clause has head `Member(x, cons(x, t))`. For atoms like
these with the same predicate and argument count, `unifyAtoms` turns
each pair of corresponding arguments into an equation. *Unification*
finds replacements for variables that make all the equations hold.
-/

namespace LogicDsl.P1

/-!
The two `Member` atoms each have an `x`. One came from applying the
`Listed` rule, and the other belongs to the membership clause. A
`Variable` pairs a name with a scope number to distinguish them. The
query uses `0`. Along a branch, each clause application takes the next
number (`1`, `2`, and so on), including repeated uses of the same clause.
The head and premises of an application share that number. Separate
branches can reuse numbers because their bindings are separate.
-/

/-- A variable identity within a search branch. -/
structure Variable where
  scope : Nat
  name : String
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-!
# Replacement functions

A clause's arguments start as `Term String` values, with a name at each
variable occurrence. When search uses the clause, `Atom.substitute`
changes those occurrences into scoped variables. For example,
`.variable "x"` becomes `.variable ⟨2, "x"⟩` in the membership clause,
giving terms of type `Term Variable`.

The *substitution* is the partial answer found so far. It is a function
`Variable → Term Variable`. Call `s v` to get the replacement for one
variable, or use `term >>= s` to replace variables throughout a term.
The `Term` monad uses `Term.substitute` for `>>=`. Its `pure` makes a
variable term, so the empty substitution `pure` returns each variable
as itself.
-/

/-- The replacement function used by term substitution. -/
abbrev Substitution := Variable → Term Variable

def Substitution.empty : Substitution :=
  pure

/-!
A binding `v ↦ value` says to replace `v` with `value`.
`replaceVariable v value` does just that, returning `pure` of the input
for every other variable. To add the binding to `s`, `Substitution.bind`
returns a function that first calls `s` and then applies the new binding
to the term it gets back. By associativity of `>>=`, applying the
combined function has the same result as applying the two replacements
in order.

The solver keeps each replacement fully rewritten. Any variable in a
returned term is still unbound, meaning that the function returns it as
`pure` of that variable. When the solver adds a binding, it has already
applied the earlier bindings to the new term and checked for an occurrence
of the variable itself.
-/

private def replaceVariable (id : Variable) (value : Term Variable) (other : Variable) :
    Term Variable :=
  if other == id then value else pure other

/-- Compose the current substitution with one binding for an unbound variable. -/
private def Substitution.bind (substitution : Substitution) (id : Variable)
    (value : Term Variable) : Substitution :=
  fun other => substitution other >>= replaceVariable id value

/-!
# From equations to an answer

`unify` applies the incoming substitution to both sides of each equation.
`unifyPending` then carries the substitution found so far and the list of
equations still to solve. When the list is empty, it returns `some` with
the substitution. Otherwise it works on the first equation.

- Drop an equation between the same variable or between equal literals.
- For any other equation with a variable on either side, try binding it
  to the other term. The *occurs-check* rejects `x = box(x)` because a
  finite term cannot contain itself inside a box. When the check passes,
  extend the substitution and use `>>=` on both sides of every remaining
  equation to apply the new binding.
- For constructor applications with equal names and argument counts, use
  `zip` to pair their arguments and put those equations first in the list.
- Return `none` for any other pair.

In the example, write `element₀` for the query variable, `x₁` for the
variable from the `Listed` rule, and `x₂` and `t₂` for the variables from
the membership clause. Matching `Listed(element₀)` with `Listed(x₁)` has
already produced `element₀ ↦ x₁`. Matching the two `Member` atoms adds
the equations `x₁ = x₂` and `cons("alice", nil()) = cons(x₂, t₂)`.

1. Bind `x₁ ↦ x₂`. Calling the composed substitution on `element₀` now
   gives `x₂`. Apply the new binding to the remaining equation.
2. Pair the arguments of the two `cons` terms. This gives `"alice" = x₂`
   followed by `nil() = t₂`.
3. Bind `x₂ ↦ "alice"`, then `t₂ ↦ nil()`. The list is empty, and calling
   the final substitution on `element₀` gives the answer `"alice"`.
-/

private abbrev Equation := Term Variable × Term Variable

private def equationVariables (equations : List Equation) : List Variable :=
  equations.flatMap fun (left, right) => left.variables ++ right.variables

private def rewriteEquations (replace : Variable → Term Variable) (equations : List Equation) :
    List Equation :=
  equations.map fun (left, right) => (left >>= replace, right >>= replace)

private def isSelfEquation (id : Variable) : Term Variable → Bool
  | .variable other => id == other
  | _ => false

/-!
# Why the loop terminates

Step 2 turns one equation into two. A binding can also enlarge a term.
Lean checks a pair of numbers for each recursive call. First compare the
number of distinct variables in the pending equations. When that count
stays equal, compare the structural size of the pending list and its
terms (`sizeOf`). This ordering is lexicographic.

- `equationVariables` gathers variable occurrences, and
  `nodup_eraseDups` justifies counting each variable once.
- A binding removes the variable it binds. The replacement gets its
  variables from the equation being solved, and the occurs-check keeps
  the bound variable out. `mem_variables_substitute` and
  `mem_variables_rewrite` track those occurrences for `bindingVariables_lt`.
  `eraseDups_length_lt_of_missing` turns the disappearing variable into
  a strict decrease in the count.
- Dropping or splitting an equation uses a subset of the old variables.
  Dropping it shrinks the list. When splitting, `sizeOf_zip_append_le`
  bounds the size of the paired arguments, and removing the enclosing
  constructors makes the total size fall. `equationMeasure_lt_of_subset`
  combines the variable bound and the size decrease.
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
    · simp [replaceVariable, same, Pure.pure, Term.variables] at newMember
      subst other
      exact ⟨restSubset oldMember, same⟩
  exact eraseDups_length_lt_of_missing present (fun member => (retained member).2 rfl)
    (fun {_} member => (retained member).1)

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

In the branch that adds a binding, `_occurs` records that the variable
is absent from the replacement. The `decreasing_by` proof uses that fact
for the variable count, and uses the size bounds in the other cases.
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

/-- Solve the equations starting from the given substitution.
Its replacements should contain only variables still unbound by it. -/
def unify (substitution : Substitution) (equations : List (Term Variable × Term Variable)) :
    Option Substitution :=
  unifyPending substitution (rewriteEquations substitution equations)

/-- Check the predicate and argument count, then solve the paired argument equations. -/
def unifyAtoms (substitution : Substitution) (goal head : Atom Variable) : Option Substitution :=
  if goal.predicate == head.predicate && goal.arguments.length == head.arguments.length then
    unify substitution (goal.arguments.zip head.arguments)
  else
    none

namespace Examples

/-!
The first evaluation checks that two successive bindings give `"alice"`
for both variables. The second checks an occurs-check failure that
appears after the first binding turns `t = box(x)` into `t = box(t)`.
-/

#eval do
  let x : Variable := ⟨0, "x"⟩
  let y : Variable := ⟨1, "y"⟩
  let equations := [(Term.variable x, Term.variable y), (.variable y, .literal "alice")]
  let substitution ← unify .empty equations
  return (substitution x, substitution y)
-- some (LogicDsl.P1.Term.literal "alice", LogicDsl.P1.Term.literal "alice")

#eval
  let x : Variable := ⟨0, "x"⟩
  let t : Variable := ⟨1, "t"⟩
  let equations := [(Term.variable x, Term.variable t), (.variable t, .constructor "box" [.variable x])]
  (unify .empty equations).isNone
-- true

end Examples

/-!
The termination proof shows that one call to the solver finishes.
Correctness would require proofs that the returned substitutions solve
the equations and that the solver finds a solution whenever one exists.
Search can keep making new calls as clause premises add more goals. P1
uses a budget for those steps and reports an incomplete search when the
budget runs out with work remaining.
-/

end LogicDsl.P1
