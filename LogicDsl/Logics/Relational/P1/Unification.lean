import LogicDsl.Logics.Relational.P1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Unification starts by applying the current substitution to every equation.
A new binding rewrites both the previous bindings and the pending equations.
The occurs-check rules out equations such as
`x = cons(x, nil())`, which have no solution among finite terms.

Lean checks termination by comparing the number of distinct variables in
the pending equations first, then their structural size as given by `sizeOf`.
A binding eliminates one variable and introduces only variables already
present in the equation. Dropping an equality or decomposing a constructor
pair decreases the structural size without increasing the variable count.
-/

namespace LogicDsl.P1

/-- Scope zero belongs to the query. Each clause application along a branch uses a fresh scope. -/
structure Variable where
  scope : Nat
  name : String
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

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

private def replaceVariable (id : Variable) (value : Term Variable) (other : Variable) :
    Term Variable :=
  if other == id then value else .variable other

/-- Add a noncyclic binding to the substitution and update its previous bindings. -/
private def Substitution.bind (substitution : Substitution) (id : Variable)
    (value : Term Variable) : Substitution :=
  let updated := substitution.bindings.map fun (key, term) =>
    (key, term.substitute (replaceVariable id value))
  ⟨(id, value) :: updated⟩

private abbrev Equation := Term Variable × Term Variable

private def equationVariables (equations : List Equation) : List Variable :=
  equations.flatMap fun (left, right) => left.variables ++ right.variables

private def rewriteEquations (replace : Variable → Term Variable) (equations : List Equation) :
    List Equation :=
  equations.map fun (left, right) => (left.substitute replace, right.substitute replace)

private def isSelfEquation (id : Variable) : Term Variable → Bool
  | .variable other => id == other
  | _ => false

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
    · simp [replaceVariable, same, Term.variables] at newMember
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

#eval do
  let x : Variable := ⟨0, "x"⟩
  let y : Variable := ⟨1, "y"⟩
  let equations := [(Term.variable x, Term.variable y), (.variable y, .literal "alice")]
  let substitution ← unify .empty equations
  return (substitution.resolve x, substitution.resolve y)
-- some (LogicDsl.P1.Term.literal "alice", LogicDsl.P1.Term.literal "alice")

#eval
  let x : Variable := ⟨0, "x"⟩
  let t : Variable := ⟨1, "t"⟩
  let equations := [(Term.variable x, Term.variable t), (.variable t, .constructor "box" [.variable x])]
  (unify .empty equations).isNone
-- true

end Examples

end LogicDsl.P1
