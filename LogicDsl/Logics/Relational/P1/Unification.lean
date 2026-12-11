import LogicDsl.Logics.Relational.P1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Unification finds replacements for variables that make two terms equal.
We need it because both the question and the clause can contain
unknowns. Call the element we are looking for `who`. Our goal is
`Member(who, cons("alice", cons("bob", nil())))`. The first clause
offers `Member(x, cons(x, t))`. Which choices make these two claims the
same?

Comparing the first arguments tells us only that `who = x`. Comparing
the second arguments tells us more. Both lists start with `cons`, so
their heads must agree and their tails must agree. We get `"alice" = x`
and `cons("bob", nil()) = t`. Now the earlier equation gives us
`who = "alice"`. Try putting those values back in the two atoms. They
are identical, down to the final `nil()`.
-/

namespace LogicDsl.P1

/-!
We used different names on paper to keep two unknowns apart. In the
program the goal can come from a rule which also calls its variable `x`.
We give each use of a clause a scope number, so the two variables are
distinct until an equation connects them. The query has scope zero.
Along a proof each clause use takes the next number, and its head and
premises share that number.
-/

/-- A variable identity within a search branch. -/
structure Variable where
  scope : Nat
  name : String
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-!
# Keeping the answer as equations are solved

A substitution records what we know so far. After solving just
`who = x`, asking for the value of `who` should return the variable term
`x`. Asking for `x` should also return `x`, because its value is still
open. That gives us a representation for a partial answer using a total
Lean function. Given any variable, the function returns its current
term. Before we solve any equations it returns each variable wrapped in
`Term.variable`, the `pure` of our term monad.
-/

/-- The replacement function used by term substitution. -/
abbrev Substitution := Variable → Term Variable

def Substitution.empty : Substitution :=
  pure

/-!
Now we learn that `x` stands for `"alice"`. Updating the entry for `x`
alone would leave the answer for `who` one step behind. To compute the
new answer for *any* variable, first ask the old substitution for its
term, then replace every occurrence of `x` in that term by `"alice"`.
For `who`, the old term was just `x`, so this composition gives us the
literal immediately. It reaches variables inside constructor arguments
in exactly the same way.

In `Substitution.bind`, the line `let var ← substitution other` uses the
term monad. It visits the variable leaves in the old answer for `other`.
At each leaf, `replaceVariable` performs the single new replacement. A
literal or a constructor with no variables keeps its value.
-/

private def replaceVariable (id : Variable) (value : Term Variable)
    (other : Variable) :
    Term Variable :=
  if other == id then value else pure other

/--
Compose the current substitution with one binding for an unbound
variable.
-/
private def Substitution.bind (substitution : Substitution) (id :
    Variable)
    (value : Term Variable) : Substitution :=
  fun other => do
    let var ← substitution other
    replaceVariable id value var

/-!
# Solving the remaining equations

The substitution preserves the answer we have built. The pending
equations describe the work left to do. Both must reflect a new binding.
Suppose the pending equations are `x = t` and `t = box(x)`. Solving the
first changes the second to `t = box(t)`. No finite tree can satisfy it.
Its own tree would have to occur strictly inside itself. Rewriting the
pending equations makes this indirect conflict visible.

We store an equation as a pair of terms. To bring a list of equations up
to date we apply a replacement to every variable on *both* sides. A
variable equated with itself already agrees and needs no binding.
-/

private abbrev Equation := Term Variable × Term Variable

private def rewriteEquations (replace : Variable → Term Variable)
    (equations : List Equation) :
    List Equation :=
  equations.map fun (left, right) =>
    let updatedLeft := do
      let id ← left
      replace id
    let updatedRight := do
      let id ← right
      replace id
    (updatedLeft, updatedRight)

private def isSelfEquation (id : Variable) : Term Variable → Bool
  | .variable other => id == other
  | _ => false

/-!
One solver step takes the first pending equation. For a variable, we
discard a self-equation, reject a proper occurrence inside the proposed
value, or install the binding and rewrite the rest. The test for an
occurrence is called the *occurs check*. For two literals the strings
must agree. For two constructor applications, equality requires the same
constructor and equal arguments in corresponding positions. Pairing
those arguments gives the next equations to solve. Comparing `nil()`
with `cons(x, t)` fails immediately, regardless of the choices for `x`
and `t`.
-/

private def solveEquation (substitution : Substitution) (left right :
    Term Variable)
    (rest : List Equation) : Option (Substitution × List Equation) :=
  match left, right with
  | .variable id, value
  | value, .variable id =>
    if isSelfEquation id value then some (substitution, rest)
    else if id ∈ value.variables then none
    else some (substitution.bind id value, rewriteEquations
      (replaceVariable id value) rest)
  | .literal a, .literal b =>
    if a == b then some (substitution, rest) else none
  | .constructor f args, .constructor g others =>
    if f == g && args.length == others.length then
      some (substitution, args.zip others ++ rest)
    else
      none
  | _, _ => none

/-!
# Why solving equations finishes

Splitting the two `cons` terms in our membership goal turned one
equation into two. Binding a variable to a long list can even increase
the size of the remaining equations. What progress can we count in both
cases?

Compare two numbers in order. The first counts distinct variables still
present in the pending equations. Binding `x` removes it everywhere, and
every variable in its replacement already occurred in the original
equation. The occurs check keeps `x` out of that replacement. Thus a
binding strictly lowers the first number, however large the new
equations become.

The second number is the structural size of the pending equations.
Splitting two constructors introduces no variables and removes the
enclosing constructors. Dropping a solved equation also introduces no
variables and reduces the size. When the first number stays the same,
the second must fall. Lean calls this ordering of pairs lexicographic.
The following definitions measure the pending work, counting repeated
occurrences of a variable only once. We need the proof that this list
has no duplicates. Then knowing that every surviving variable occurs in
the old list gives an upper bound on the number of survivors.
-/

private def equationVariables (equations : List Equation) : List
    Variable :=
  equations.flatMap fun (left, right) => left.variables ++
    right.variables

private noncomputable abbrev equationMeasure (equations : List Equation)
    : Nat × Nat :=
  ((equationVariables equations).eraseDups.length, sizeOf equations)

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
To justify the count after a binding, take any variable that survives
rewriting. Where could it have come from? At a variable leaf, it occurs
in that leaf’s replacement. At a constructor, it must occur in some
rewritten argument, so we ask the same question about that smaller term.
The next two lemmas carry this observation from one term to both sides
of every pending equation.
-/

private theorem mem_variables_substitute (term : Term Variable) {replace
    : Variable → Term Variable}
    {id : Variable} (member : id ∈ (term.substitute replace).variables)
      :
    ∃ original ∈ term.variables, id ∈ (replace original).variables := by
  match term with
  | .variable original =>
    exact ⟨original, by simp [Term.variables], by simpa
      [Term.substitute] using member⟩
  | .literal _ => simp [Term.substitute, Term.variables] at member
  | .constructor name args =>
    simp only [Term.substitute, Term.variables, List.flatMap_map,
      List.mem_flatMap] at member ⊢
    obtain ⟨argument, inArgs, inResult⟩ := member
    obtain ⟨original, inArgument, inReplacement⟩ :=
      mem_variables_substitute argument inResult
    exact ⟨original, ⟨argument, inArgs, inArgument⟩, inReplacement⟩
termination_by sizeOf term
decreasing_by
  have smaller := List.sizeOf_lt_of_mem inArgs
  simp only [Term.constructor.sizeOf_spec]
  omega

private theorem mem_variables_rewrite {equations : List Equation}
    {replace : Variable → Term Variable}
    {id : Variable} (member : id ∈ equationVariables (rewriteEquations
      replace equations)) :
    ∃ original ∈ equationVariables equations, id ∈ (replace
      original).variables := by
  simp only [equationVariables, rewriteEquations, List.flatMap_map,
    List.mem_flatMap,
    List.mem_append] at member ⊢
  obtain ⟨⟨left, right⟩, inEquations, inResult⟩ := member
  rcases inResult with fromLeft | fromRight
  · obtain ⟨original, inLeft, inReplacement⟩ :=
      mem_variables_substitute left fromLeft
    exact ⟨original, ⟨(left, right), inEquations, .inl inLeft⟩,
      inReplacement⟩
  · obtain ⟨original, inRight, inReplacement⟩ :=
    mem_variables_substitute right fromRight
    exact ⟨original, ⟨(left, right), inEquations, .inr inRight⟩,
      inReplacement⟩

/-!
We can now count the survivors. If each surviving variable belonged to
the original list and one original variable is missing, the deduplicated
list is strictly shorter. For a binding, the missing variable is the one
just bound. Every survivor came either from an untouched leaf or from
the replacement term in the equation we just solved.
-/

private theorem eraseDups_length_lt_of_missing {before after : List
    Variable} {id : Variable}
    (present : id ∈ before) (removed : id ∉ after) (subset : after ⊆
      before) :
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

private theorem bindingVariables_lt (id : Variable) (value : Term
    Variable)
    (rest before : List Equation) (present : id ∈ equationVariables
      before)
    (valueSubset : value.variables ⊆ equationVariables before)
    (restSubset : equationVariables rest ⊆ equationVariables before)
    (absent : id ∉ value.variables) :
    (equationVariables (rewriteEquations (replaceVariable id value)
      rest)).eraseDups.length <
      (equationVariables before).eraseDups.length := by
  have retained {other : Variable}
      (member : other ∈ equationVariables (rewriteEquations
        (replaceVariable id value) rest)) :
      other ∈ equationVariables before ∧ other ≠ id := by
    obtain ⟨original, oldMember, newMember⟩ := mem_variables_rewrite
      member
    by_cases same : original = id
    · simp [replaceVariable, same] at newMember
      exact ⟨valueSubset newMember, fun equal => absent (equal ▸
        newMember)⟩
    · simp [replaceVariable, same, Pure.pure, Term.variables]
        at newMember
      subst other
      exact ⟨restSubset oldMember, same⟩
  exact eraseDups_length_lt_of_missing present (fun member =>
    (retained member).2 rfl)
    (fun {_} member => (retained member).1)

/-!
For a constructor step, pairing the arguments creates new equation
pairs. We need to account for those pairs before claiming a decrease in
size. Induction on the argument lists bounds the size of the pairs and
the remaining equations by the combined size of the lists and the
remainder. Removing the two outer constructors then makes the decrease
strict.
-/

private theorem sizeOf_zip_append_le (left right : List (Term Variable))
    (rest : List Equation) :
    sizeOf (left.zip right ++ rest) ≤ sizeOf left + sizeOf right +
      sizeOf rest := by
  induction left generalizing right with
  | nil => simp
  | cons leftHead leftTail ih =>
    cases right with
    | nil => simp
    | cons rightHead rightTail =>
      have bound := ih rightTail
      simp only [List.zip_cons_cons, List.cons_append,
        List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      omega

private theorem equationMeasure_lt_of_subset {after before : List
    Equation}
    (subset : equationVariables after ⊆ equationVariables before)
    (smaller : sizeOf after < sizeOf before) :
    Prod.Lex (· < ·) (· < ·) (equationMeasure after) (equationMeasure
      before) := by
  have contained : (equationVariables after).eraseDups ⊆
    (equationVariables before).eraseDups := by
    intro id member
    exact List.mem_eraseDups.mpr (subset (List.mem_eraseDups.mp member))
  have lengthBound := (nodup_eraseDups (equationVariables
    after)).length_le_of_subset contained
  rcases Nat.lt_or_eq_of_le lengthBound with fewer | same
  · exact Prod.Lex.left _ _ fewer
  · unfold equationMeasure
    rw [same]
    exact Prod.Lex.right _ smaller

private theorem equationVariables_tail_subset (head : Equation) (rest :
    List Equation) :
    equationVariables rest ⊆ equationVariables (head :: rest) := by
  simpa only [equationVariables, List.flatMap_cons] using
    List.subset_append_right (head.1.variables ++ head.2.variables)
      (equationVariables rest)

private theorem equationVariables_decompose_subset (f g : String) (left
    right : List (Term Variable))
    (rest : List Equation) : equationVariables (left.zip right ++ rest)
      ⊆
      equationVariables ((Term.constructor f left, Term.constructor g
        right) :: rest) := by
  intro id member
  simp only [equationVariables, List.flatMap_append,
    List.mem_append] at member
  rw [equationVariables, List.flatMap_cons, List.mem_append]
  rcases member with paired | inRest
  · obtain ⟨⟨leftTerm, rightTerm⟩, inZip, inPair⟩ :=
      List.mem_flatMap.mp paired
    have sides := List.of_mem_zip inZip
    apply Or.inl
    simp only [List.mem_append, Term.variables, List.mem_flatMap]
    exact (List.mem_append.mp inPair).elim
      (fun fromLeft => .inl ⟨leftTerm, sides.1, fromLeft⟩)
      (fun fromRight => .inr ⟨rightTerm, sides.2, fromRight⟩)
  · exact Or.inr inRest

/-!
When fewer variables remain, the first component alone justifies the
step. When the counts agree, we use the size bound on the second.

Each successful case of `solveEquation` now has a reason to make
progress. A binding uses the strict decrease in variable count. Dropping
or splitting uses the subset of variables that remain and the decrease
in structural size. The following theorem selects the corresponding
argument from the result of one actual step. A failure contradicts the
hypothesis `step`. In a successful case, equality of the returned
pairs identifies `pending` with the equations produced by that case.
-/

private theorem solveEquation_decreases {substitution updated :
    Substitution}
    {left right : Term Variable} {rest pending : List Equation}
    (step : solveEquation substitution left right rest = some (updated,
      pending)) :
    Prod.Lex (· < ·) (· < ·) (equationMeasure pending) (equationMeasure
      ((left, right) :: rest)) := by
  unfold solveEquation at step
  split at step <;> try contradiction
  all_goals split at step <;> try contradiction
  all_goals try (split at step <;> try contradiction)
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at step
    obtain ⟨rfl, rfl⟩ := step
  all_goals
    first
    | exact equationMeasure_lt_of_subset (equationVariables_tail_subset
      _ _) (by
        simp only [List.cons.sizeOf_spec]
        omega)
    | apply Prod.Lex.left
      refine bindingVariables_lt _ _ _ _ ?_ ?_
        (equationVariables_tail_subset _ _) (by assumption)
      · simp [equationVariables, Term.variables]
      · intro other member
        simp [equationVariables, member]
    | rename_i f args g others eligible
      apply equationMeasure_lt_of_subset
        (equationVariables_decompose_subset f g args others rest)
      have bound := sizeOf_zip_append_le args others rest
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec,
        Term.constructor.sizeOf_spec]
      omega

/-!
# The unification loop in Lean

`unifyPending` repeats `solveEquation` until the list is empty or a step
returns `none`. The equality named `_step` records which result a
successful call produced. Lean uses `solveEquation_decreases` with that
equality to justify the recursive call.
-/

private def unifyPending (substitution : Substitution) (equations : List
    Equation) :
    Option Substitution :=
  match equations with
  | [] => some substitution
  | (left, right) :: rest =>
    match _step : solveEquation substitution left right rest with
    | none => none
    | some (updated, pending) => unifyPending updated pending
termination_by equationMeasure equations
decreasing_by
  exact solveEquation_decreases _step

/-!
A later goal can mention a variable solved in an earlier goal. Before
the first step we therefore rewrite the new equations with the incoming
substitution. One traversal suffices provided each variable still
appearing in a replacement is unbound, meaning that looking it up
returns that same variable term. The empty substitution has this
property. Each binding maintains it by rewriting both the earlier
replacements and all pending equations. The atom entry point checks that
the predicate and argument counts agree before pairing arguments. An
unequal count would leave an argument unexamined by `zip`.
-/

/-- Solve the equations starting from the given substitution.
Its replacements should contain only variables still unbound by it. -/
def unify (substitution : Substitution) (equations : List (Term Variable
    × Term Variable)) :
    Option Substitution :=
  unifyPending substitution (rewriteEquations substitution equations)

/--
Check the predicate and argument count, then solve the paired argument
equations.
-/
def unifyAtoms (substitution : Substitution) (goal head : Atom Variable)
    : Option Substitution :=
  if goal.predicate == head.predicate && goal.arguments.length ==
    head.arguments.length then
    unify substitution (goal.arguments.zip head.arguments)
  else
    none

namespace Examples

/-!
The first evaluation isolates the two bindings that determined our
membership answer. If `x = y` and then `y = "alice"`, predict the result
of looking up each variable in the final substitution.
-/

#eval do
  let x : Variable := ⟨0, "x"⟩
  let y : Variable := ⟨1, "y"⟩
  let equations := [(Term.variable x, Term.variable y), (.variable y,
    .literal "alice")]
  let substitution ← unify .empty equations
  return (substitution x, substitution y)

/-!
Now predict whether the indirect cycle from the earlier equations
succeeds. The example asks `isNone`, so a result of `true` means the
occurs check has rejected the binding.
-/

#eval
  let x : Variable := ⟨0, "x"⟩
  let t : Variable := ⟨1, "t"⟩
  let equations := [(Term.variable x, Term.variable t), (.variable t,
    .constructor "box" [.variable x])]
  (unify .empty equations).isNone

end Examples

/-!
We now have a terminating test for one clause head against one goal. The
termination proof establishes that the solver returns. Proving that
every returned substitution solves the equations and that every solvable
input succeeds would require additional theorems. A successful match
leaves the clause’s premises to prove, and several clauses can fit the
same goal. How do we follow those alternatives?
-/

end LogicDsl.P1
