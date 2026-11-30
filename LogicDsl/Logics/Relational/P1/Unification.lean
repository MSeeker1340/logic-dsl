import LogicDsl.Logics.Relational.P1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
`#query Listed` asks which values of `element` make `Listed(element)`
provable. Search starts with that atom. The atom it is trying to prove at
any step is called the *goal*. To try a clause, search first matches its
head with the goal. If the match succeeds, the clause's premises become
atoms to prove next.

Use the list membership example with just `"alice"` in the list. The rule
for `Listed` asks search to prove `Member(x, cons("alice", nil()))`. The
clause for membership at the front of a list has head `Member(x, cons(x, t))`.
Both atoms have the same predicate and number of arguments, so `unifyAtoms`
pairs their arguments to get two equations. *Unification* means finding
replacements for variables that make all those equations hold at once.
-/

namespace LogicDsl.P1

/-!
The `x` in the `Member` goal came from the `Listed` rule. The `x` in the
head belongs to the membership clause we are now trying. `Variable` adds
a scope number to each name so the solver can tell them apart. The query
uses `0`. Successive clause applications on one branch use `1`, `2`, `3`,
and so on, including repeated uses of the same recursive clause. Each
application uses one number throughout its head and premises. Separate
branches can reuse numbers because they keep separate bindings.
-/

/-- The written name and scope number that together identify a variable in a search branch. -/
structure Variable where
  scope : Nat
  name : String
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-!
The type parameter in `Term α` tells us what a variable carries. A stored
clause has `Atom String` values for its head and premises, with arguments
of type `Term String`. On application, `Atom.substitute` uses
term substitution to turn each `.variable "x"` into a scoped variable,
such as `.variable ⟨2, "x"⟩`. The resulting arguments have type
`Term Variable`, including the terms inside constructor applications.
Write `element₀` for the query variable, `x₁` for the variable from the
`Listed` rule, and `x₂` and `t₂` for the variables in the `Member` head.

Search starts with the substitution `empty`. By the time it reaches the
`Member` match, matching `Listed(element₀)` with `Listed(x₁)` has given
us the *binding* `element₀ ↦ x₁`. This says to use the term `x₁` wherever
`element₀` appears. A *substitution* stores the bindings found so far.
Each entry pairs a `Variable` with a `Term Variable`, so a replacement
can be a variable, a literal, or a constructor application.

`resolve` looks up one variable and returns the variable itself if the
list has no entry for it. `apply` uses this lookup throughout a term. One
lookup per occurrence is enough because each stored replacement can
contain only variables that still have no binding. For now, `x₁` is such
a variable.
-/

/-- Replacement terms for variables. Each stored term uses only variables without a binding. -/
structure Substitution where
  private mk ::
  private bindings : List (Variable × Term Variable)
  deriving Repr

def Substitution.empty : Substitution :=
  ⟨[]⟩

/-- Return the stored replacement or the variable itself. -/
def Substitution.resolve (substitution : Substitution) (id : Variable) : Term Variable :=
  (substitution.bindings.lookup id).getD (pure id)

def Substitution.apply (substitution : Substitution) (term : Term Variable) : Term Variable :=
  term >>= substitution.resolve

/-!
`Monad Term` uses `Term.variable : α → Term α` for `pure` and
`Term.substitute : Term α → (α → Term β) → Term β` for bind (`>>=`).
This is the free term monad for our syntax. `substitute`
walks the tree and inserts the term supplied for each variable, rebuilding
the enclosing constructors. For example, applying `element₀ ↦ x₁` to
`cons("alice", cons(element₀, nil()))` gives
`cons("alice", cons(x₁, nil()))`, replacing the variable in the inner
`cons`.

`apply` supplies `resolve` as the replacement function, with `pure id`
rebuilding the variable term when the lookup has no entry.
Giving a clause's variables their scope uses the same operation with a
function from `String` to `Term Variable`, so the result changes from
`Term String` to `Term Variable`.

The `LawfulMonad Term` proof checks that binding a single variable calls
the replacement function directly, and that using `pure` as the
replacement rebuilds the input. It also checks that two substitution
passes can be combined by applying the second replacement inside each
term supplied by the first.

If we later bind `x₁`, the old entry for `element₀` needs to use the new
value too. In `Substitution.bind`, *bind* means adding an entry to the
substitution. The function rewrites each old entry before it adds the new
one, using `>>=` with `replaceVariable` for each rewrite,
which supplies a replacement for one variable at a time. The solver
applies the existing bindings and checks for a self-reference before it
calls `bind`. The updated terms therefore contain only variables that
are still unbound.
-/

private def replaceVariable (id : Variable) (value : Term Variable) (other : Variable) :
    Term Variable :=
  if other == id then value else pure other

/-- Rewrite earlier replacements and add the new binding. -/
private def Substitution.bind (substitution : Substitution) (id : Variable)
    (value : Term Variable) : Substitution :=
  let updated := substitution.bindings.map fun (key, term) =>
    (key, term >>= replaceVariable id value)
  ⟨(id, value) :: updated⟩

/-!
# Finding bindings from equations

The solver has two things to keep track of. The substitution records
what it has worked out. A list of pending equations records what remains
to be made equal. `unify` first applies the existing bindings to both
sides of each equation, then hands the list to `unifyPending`.

An empty list means the match succeeded, so the loop returns the
substitution in `some`. Otherwise the first equation determines the step.

- **Same variable or equal literals.** The equation already holds. Drop it.
- **A variable and another term.** Try using that term as the replacement.
  The *occurs-check* looks for the variable inside the proposed term.
  For example, `x = box(x)` would require a finite term to contain itself
  inside a box. That fails. When the check succeeds, `bind` records the
  new binding and `rewriteEquations` applies it to the remaining equations
  using `>>=` on both sides.
- **Two constructor applications with the same name and argument count.**
  Pair their arguments with `zip` and put the resulting equations at the
  front of the list.
- **Any other pair.** The terms clash, so the loop returns `none`.

For the `Member` match, we start with `element₀ ↦ x₁` and the equations
`x₁ = x₂` and `cons("alice", nil()) = cons(x₂, t₂)`.

1. Bind `x₁ ↦ x₂`. As `bind` updates the earlier entry, `element₀` now
   points to `x₂`. The loop applies the new binding to the remaining
   equation and moves on to its two `cons` terms.
2. Both `cons` terms have two arguments. Pairing them yields
   `"alice" = x₂` and `nil() = t₂`.
3. Bind `x₂ ↦ "alice"`. Rewriting the earlier entries makes all three
   variables `element₀`, `x₁`, and `x₂` resolve directly to `"alice"`.
   The last equation binds `t₂ ↦ nil()`.

The pending list is now empty. The match returns the substitution, and
the binding for `element₀` gives the query answer `"alice"`.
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

In step 2 the list grew from one equation to two. A binding can also
enlarge the terms that remain. Lean checks termination with two numbers
instead of equation count alone. `termination_by` compares the number of
distinct pending variables first, then the structural size of the list
and its terms (`sizeOf`). This is *lexicographic order*. A drop in the
variable count suffices. If that count stays the same, size must drop.

- **Counting variables.** `equationVariables` collects occurrences from
  both sides. `nodup_eraseDups` justifies counting each distinct variable
  once after `eraseDups` removes duplicates.
- **Adding a binding.** `mem_variables_substitute` and `mem_variables_rewrite`
  track which variables a rewrite can introduce. `bindingVariables_lt`
  uses them to show that all remaining variables were already in the
  old equations. Even the variables in the replacement term were in the
  first equation. The occurs-check ensures the variable just bound is
  gone, so `eraseDups_length_lt_of_missing` gives a strict decrease.
- **Dropping or splitting an equation.** The tail and decomposition
  subset lemmas show that every variable comes from the old list.
  Dropping an equation removes a list entry. For splitting, `sizeOf_zip_append_le`
  bounds the size of the new pairs and list entries. Removing the outer
  constructors makes the total smaller. `equationMeasure_lt_of_subset`
  combines the bound on variables with the drop in size.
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

The code branches on the first equation. The `if` that performs the
occurs-check gives Lean a proof of the condition in each branch. In the
branch that adds the binding, `_occurs` says the variable is absent from
its proposed replacement. The `decreasing_by` proof uses that fact for
the binding call and uses the size bounds for the other recursive calls.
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

/-- Apply the existing substitution to the equations and solve the resulting list. -/
def unify (substitution : Substitution) (equations : List (Term Variable × Term Variable)) :
    Option Substitution :=
  unifyPending substitution (rewriteEquations substitution.resolve equations)

/-- Check the predicate and argument count, then solve the paired argument equations. -/
def unifyAtoms (substitution : Substitution) (goal head : Atom Variable) : Option Substitution :=
  if goal.predicate == head.predicate && goal.arguments.length == head.arguments.length then
    unify substitution (goal.arguments.zip head.arguments)
  else
    none

namespace Examples

/-!
The first example runs just the two binding steps that make both
variables resolve to `"alice"`.
-/

#eval do
  let x : Variable := ⟨0, "x"⟩
  let y : Variable := ⟨1, "y"⟩
  let equations := [(Term.variable x, Term.variable y), (.variable y, .literal "alice")]
  let substitution ← unify .empty equations
  return (substitution.resolve x, substitution.resolve y)
-- some (LogicDsl.P1.Term.literal "alice", LogicDsl.P1.Term.literal "alice")

/-!
The second example checks that rewriting can expose a cycle. After
binding `x ↦ t`, the loop sees `t = box(t)` and rejects it.
-/

#eval
  let x : Variable := ⟨0, "x"⟩
  let t : Variable := ⟨1, "t"⟩
  let equations := [(Term.variable x, Term.variable t), (.variable t, .constructor "box" [.variable x])]
  (unify .empty equations).isNone
-- true

end Examples

/-!
Lean checks that every call to this solver finishes. Correctness would
also require proofs that each returned substitution makes the equations
equal and that the solver finds a solution whenever one exists.

Search uses the solver to test matches. A match can produce more atoms to
prove, so search can keep going after a single call finishes. With
recursive clauses and constructors, deciding whether an atom has a proof
is undecidable in general. P1 limits the number of search states visited
and reports an incomplete search if work remains.
-/

end LogicDsl.P1
