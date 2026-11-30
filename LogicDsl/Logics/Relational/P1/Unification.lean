import LogicDsl.Logics.Relational.P1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
How can we make `pair(x, x)` and `pair(y, box("alice"))` equal? Their first
arguments give the equation `x = y`. Their second arguments give
`x = box("alice")`. Both equations hold if we replace each of `x` and `y`
with `box("alice")`.

We write `x ↦ box("alice")` for a *binding* that replaces `x` with the term
`box("alice")`. A *substitution* collects such bindings. *Unification*
works out a substitution that makes the equations hold together.
-/

namespace LogicDsl.P1

/-!
A `Variable` pairs a name with a scope number. Query variables use scope
`0`. Along one search branch, successive clause applications use `1`, `2`,
`3`, and so on. Each application assigns its number to every variable in
the head and premises. Two applications of the same recursive clause can
thus give its `x` the distinct identities `⟨2, "x"⟩` and `⟨3, "x"⟩`.
Sibling branches can reuse scope numbers because each has its own search
state and substitution.
-/

/-- Scope zero belongs to the query. Each clause application along a branch uses a fresh scope. -/
structure Variable where
  scope : Nat
  name : String
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-!
The parameter `α` in `Term α` is the type of the identifier stored by
`.variable`, including variables nested in constructor arguments. The head
and premises of a stored clause are `Atom String` values. Their arguments
are `Term String`, so their variables carry source names. When search applies
the clause, `SearchState.resolve` passes those atoms to `Atom.substitute`
with a replacement function of the form `fun name => .variable ⟨scope, name⟩`.
`Term.substitute` applies this function at each variable occurrence.

At scope `2`, the clause term `.constructor "box" [.variable "x"]` becomes
`.constructor "box" [.variable ⟨2, "x"⟩]`. Its type is `Term Variable`.
That type can also represent a literal such as `.literal "alice"`.
Each binding pairs a scoped `Variable` with a whole `Term Variable`, so the
query's `⟨0, "x"⟩` can be bound to the box containing `⟨2, "x"⟩`. The
variable inside the box carries its scope even when the term is stored in
the substitution.

`empty` starts with an empty list. With only `x ↦ y` in the list,
`resolve` finds `y` when asked about `x`. Asking about `y` returns `y` itself
because it has no entry. `apply` uses `Term.substitute` to do that lookup
throughout a term, so applying this substitution to `pair(x, y)` gives
`pair(y, y)`.

The *domain* is the set of variables with entries in the list. Each stored
replacement contains only variables outside the domain. This invariant
lets `resolve` use one lookup even when the replacement is a compound term.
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
Once we learn `y ↦ box("alice")`, `y` enters the domain. `bind` replaces
`y` in all the older entries before adding the new entry. The old binding
for `x` becomes `x ↦ box("alice")`, ready to use in one lookup.
`replaceVariable` supplies this single replacement to `Term.substitute`
and preserves variables other than `y`. The loop gives `bind` a term with
the current bindings already applied and with the newly bound variable
absent, so all the updated entries satisfy the invariant.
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
# Working through the equations

`unifyPending` carries the substitution found so far and a list of
equations still to solve. `unify` applies the incoming substitution to both
sides of every equation before entering the loop. `rewriteEquations` does
this by calling `Term.substitute` on each side with the supplied replacement.

Start with `empty` and the single pair equation from the beginning.

1. The two constructor applications have the same name and number of
   arguments. The loop uses `zip` to replace their equation with
   `x = y` and `x = box("alice")`, in that order.
2. The first equation binds `x ↦ y`. In the equation still pending, the
   loop replaces `x` with `y`, so the next equation is `y = box("alice")`.
3. The next binding, `y ↦ box("alice")`, also updates the older binding
   for `x`. The list of equations is now empty. The loop returns `some`
   with both bindings.

The loop drops `x = x` and equal pairs of literals as solved. Different
literals, incompatible constructor names or argument counts, and a literal
paired with a constructor all return `none`. A variable on either side can
be bound if its proposed replacement is free of that variable.

The *occurs-check* uses `DecidableEq` to test whether the variable occurs in
its proposed replacement. For `x = box(x)`, any finite term chosen for `x`
would have to equal a box containing that same term. The box is bigger than
its contents, so the loop returns `none`. The loop handles `x = x` before
the occurs-check because that equation holds for any replacement.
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

Binding can copy a large term into several remaining equations, while
decomposing a constructor equation can make the list longer. Lean's
`termination_by` compares a pair in *lexicographic order*. It compares the
number of distinct variables first. The total structural size given by
`sizeOf` decides the comparison when those counts are equal.

The helper lemmas justify this measure for `decreasing_by`. Binding removes
a variable from the pending equations. Discarding an equation or decomposing
constructors shrinks their structural size without introducing variables.
`equationVariables` collects the occurrences from both sides of every
equation, and `eraseDups` turns that list into one entry per distinct variable.
`LawfulBEq` connects the Boolean equality used here to ordinary equality
in the proofs.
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
To show that binding makes the variable count fall, we first track where
variables in a rewritten equation come from. `mem_variables_substitute`
traces a variable in a rewritten term to the replacement for some variable
in the original term. `mem_variables_rewrite` extends that argument to both
sides of every equation.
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
`bindingVariables_lt` uses this account to show that every variable left
after binding was already present in the pending equations. An unchanged
variable came from the remaining equations, and a variable introduced by
the replacement came from the other side of the equation being solved.
The occurs-check guarantees that the bound variable is absent from its
replacement, so it disappears from the pending equations. With that variable
missing and all the others accounted for, `eraseDups_length_lt_of_missing`
gives a strict decrease in the first component of the measure.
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
Discarding a solved equation or decomposing a constructor equation leaves
only variables drawn from the old equation list. The tail and decomposition
subset lemmas establish this. Discarding cuts off one list entry. For
decomposition, `sizeOf_zip_append_le` accounts for the pairs and list entries
created by `zip`. Removing the two enclosing constructor terms still makes
the structural size decrease. `equationMeasure_lt_of_subset` uses the
subset bound to obtain `Prod.Lex.left` when the variable count falls, or
uses the size decrease in `Prod.Lex.right` when the count stays equal.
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

In the binding branch of `unifyPending`, the hypothesis `_occurs` records
the variable's absence from its proposed replacement. `decreasing_by`
passes that evidence to `bindingVariables_lt` to justify the recursive
call that rewrites the rest of the equations.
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

/-!
To match a goal with a clause head, `unifyAtoms` first compares their
predicates and argument counts. It then pairs corresponding arguments to
form the equations that `unify` must solve.
-/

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

/-!
Applying a binding can expose a cycle in a pending equation. With `x = t`
and `t = box(x)`, the first step binds `x ↦ t`, so the second equation
becomes `t = box(t)`. The occurs-check then rejects the new equation.
-/

#eval
  let x : Variable := ⟨0, "x"⟩
  let t : Variable := ⟨1, "t"⟩
  let equations := [(Term.variable x, Term.variable t), (.variable t, .constructor "box" [.variable x])]
  (unify .empty equations).isNone
-- true

end Examples

/-!
The decrease proof establishes that unification returns on every finite
input. Correctness would require separate theorems showing that a returned
substitution satisfies the original equations and that a most general
solution is found whenever a solution exists.

Proof search uses unification at each clause application. The sequence of
applications can continue indefinitely even though each individual call to
unification finishes. Entailment for definite Horn clauses with function
symbols is undecidable in general. P1's search budget caps the number of
states visited and lets the search report that it stopped with work pending.
-/

end LogicDsl.P1
