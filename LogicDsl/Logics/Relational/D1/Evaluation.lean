import LogicDsl.Logics.Relational.D1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Evaluation
import Std.Data.HashSet.Lemmas
import Std.Data.ExtHashMap.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Matching a positive premise against known tuples extends an assignment.
A repeated variable must keep the value it already has. Joining the premises
this way supplies values for variables in the premises. The other binders
range over the program's finite domain.
-/

namespace LogicDsl.D1

open LogicDsl.F0 (FactSet GroundAtom)
open LogicDsl.Q1 (Assignment Term)

/-- Names in the input facts or in any rule atom, each listed once. -/
def programDomain (facts : FactSet) (atoms : List Q1.Atom) : List String :=
  let ruleConstants := atoms.flatMap fun atom =>
    atom.arguments.filterMap fun
      | .constant name => some name
      | .variable _ => none
  (Q1.activeDomain facts ++ ruleConstants).eraseDups

private def matchArguments (assignment : Assignment) : List Term → List String → Option Assignment
  | [], [] => some assignment
  | term :: terms, value :: values => do
    let next ← match term with
      | .constant name => if name == value then some assignment else none
      | .variable name =>
        match assignment[name]? with
        | some previous => if previous == value then some assignment else none
        | none => some (assignment.insert name value)
    matchArguments next terms values
  | _, _ => none

/-- The partial assignments that match every atom against the given facts. -/
def joinAtoms (facts : FactSet) (atoms : List Q1.Atom) : List Assignment :=
  atoms.foldl (init := [Assignment.empty]) fun assignments premise =>
    let tuples := facts.tuples premise.relation
    assignments.flatMap fun assignment =>
      tuples.filterMap (matchArguments assignment premise.arguments)

/-!
Each missing binder contributes one choice per name in the domain.
With no names, a quantified rule has no instance. A ground rule can
still fire when its premises hold, using the empty assignment.
-/

/-- Extend the assignment with all choices for the missing binders. -/
def completeAssignment (binders domain : List String)
    (assignment : Assignment) : List Assignment :=
  let missing := binders.filter fun name => (assignment[name]?).isNone
  missing.foldl (init := [assignment]) fun assignments name =>
    assignments.flatMap fun candidate => domain.map (candidate.insert name)

/-- Substitute values for an atom's variables, if the assignment supplies them all. -/
def groundAtom (assignment : Assignment) (atom : Q1.Atom) : Option GroundAtom := do
  let arguments ← atom.arguments.mapM (Q1.Term.value assignment)
  return ⟨atom.relation, arguments⟩

/-- Heads derived in one round from the given fact set over the fixed domain. -/
def Rule.oneStepConsequences (rule : Rule) (facts : FactSet) (domain : List String) : List GroundAtom :=
  let partialAssignments := joinAtoms facts rule.premises
  let assignments := partialAssignments.flatMap (completeAssignment rule.binders domain)
  assignments.filterMap fun assignment => groundAtom assignment rule.head

/-!
For a head of arity k over n names there are at most n to the power k
candidate tuples. Summing over the heads bounds the number of new facts.
-/

/-- Sum the sizes of the tuple spaces for the given heads over the domain. -/
def headTupleBound (domain : List String) (heads : List Q1.Atom) : Nat :=
  (heads.map fun head => domain.length ^ head.arguments.length).sum

private def deriveHeads (rules : List Rule) (domain : List String) (facts : FactSet) :
    List GroundAtom :=
  rules.flatMap (·.oneStepConsequences facts domain)

/-!
# Why materialization reaches the least fixed point

Fix the rules and the domain computed from the input. One round preserves
the current facts and adds the heads it derives. `FactSubset` compares sets
by which facts they contain. `ClosedUnder` says every head from another
round already belongs to the set. Such a round leaves membership
unchanged, which makes the set a fixed point.

The termination measure counts the facts still absent from the finite
program universe. Every growing round decreases this count. To show
leastness, take any closed set containing the input. Positive premises
that match the current facts also match that larger set. Since it is
closed, it contains the derived heads too. Induction shows that it
contains the result of every round.
-/

/-- Each fact in the first set also belongs to the second set. -/
def FactSubset (first second : FactSet) : Prop :=
  ∀ {atom : GroundAtom}, atom ∈ first → atom ∈ second

/-- Every one-step rule consequence over the given domain already belongs to the facts. -/
def ClosedUnder (rules : List Rule) (domain : List String) (facts : FactSet) : Prop :=
  ∀ head ∈ deriveHeads rules domain facts, head ∈ facts

/-!
Inserting derived heads can only shrink the complement of the current
facts. In a growing round, one head belongs to the old complement and
disappears from the new one, so the complement's size strictly decreases.
-/

private theorem subset_size_le {first second : FactSet} (included : FactSubset first second) :
    first.size ≤ second.size := by
  rw [← Std.HashSet.size_inter_eq_size_left (fun _ => included)]
  exact Std.HashSet.size_inter_le_size_right

private theorem complement_decrease {space facts : FactSet} {heads : List GroundAtom}
    (supported : ∀ head ∈ heads, head ∈ space) (grows : heads.all facts.contains = false) :
    (space \ facts.insertMany heads).size < (space \ facts).size := by
  obtain ⟨head, derived, absent⟩ := List.all_eq_false.mp grows
  have goesAway : head ∉ space \ facts.insertMany heads := by
    simp [Std.HashSet.mem_insertMany_list, derived]
  -- Restoring the removed head still gives a subset of the old complement.
  have fits : FactSubset ((space \ facts.insertMany heads).insert head) (space \ facts) := by
    grind [FactSubset, Std.HashSet.mem_diff_iff, Std.HashSet.mem_iff_contains]
  have smaller := subset_size_le fits
  rw [Std.HashSet.size_insert, ite_eq_right goesAway] at smaller
  exact Nat.lt_of_succ_le smaller

/-!
The universe includes each relation and arity pair appearing in the
input facts or in any rule atom. For each pair it contains every tuple
of that arity over the fixed domain. Arity zero contributes the empty
tuple. A set keeps just one copy of each ground fact.
-/

private def domainTuples (domain : List String) : Nat → List (List String)
  | 0 => [[]]
  | arity + 1 => domain.flatMap fun value => (domainTuples domain arity).map (value :: ·)

private theorem mem_domainTuples {domain values : List String} {arity : Nat} :
    values ∈ domainTuples domain arity ↔ values.length = arity ∧ values ⊆ domain := by
  induction arity generalizing values with
  | zero => cases values <;> simp [domainTuples]
  | succ arity ih => cases values <;> simp [domainTuples, ih, and_assoc, and_left_comm, and_comm]

private def programSignatures (facts : FactSet) (atoms : List Q1.Atom) : List (String × Nat) :=
  (facts.toList.map fun fact => (fact.relation, fact.arguments.length)) ++
    (atoms.map fun atom => (atom.relation, atom.arguments.length))

private def programUniverse (facts : FactSet) (rules : List Rule) (domain : List String) : FactSet :=
  Std.HashSet.ofList ((programSignatures facts (rules.flatMap Rule.atoms)).flatMap
    fun (relation, arity) => (domainTuples domain arity).map (fun values => ⟨relation, values⟩))

private theorem mem_programUniverse {facts : FactSet} {rules : List Rule} {domain : List String}
    {atom : GroundAtom} :
    atom ∈ programUniverse facts rules domain ↔
      (atom.relation, atom.arguments.length) ∈ programSignatures facts (rules.flatMap Rule.atoms) ∧
        atom.arguments ⊆ domain := by
  simp only [programUniverse, Std.HashSet.mem_ofList, List.contains_iff_mem,
    List.mem_flatMap, List.mem_map, mem_domainTuples]
  exact ⟨fun ⟨⟨_, _⟩, signature, _, ⟨arity, names⟩, rfl⟩ =>
    ⟨by simpa [arity] using signature, names⟩,
    fun ⟨signature, names⟩ => ⟨_, signature, _, ⟨rfl, names⟩, by cases atom; rfl⟩⟩

/-!
We next show that rule evaluation uses only domain names. For a fact this
means each tuple entry is in the domain. For an assignment it means every
successful lookup returns a domain name. Matching can keep an old binding
or copy a value from a fact tuple. Completing an assignment can also pick
a name directly from the domain. Each operation preserves the assignment
condition when started with an empty assignment or one that already meets it.
-/

private def AssignmentInDomain (domain : List String) (assignment : Assignment) : Prop :=
  ∀ {name value : String}, assignment[name]? = some value → value ∈ domain

private def FactsInDomain (domain : List String) (facts : FactSet) : Prop :=
  ∀ fact ∈ facts, fact.arguments ⊆ domain

private theorem insertAssignment_inDomain {domain : List String} {assignment : Assignment}
    {name value : String} (valid : AssignmentInDomain domain assignment) (inDomain : value ∈ domain) :
    AssignmentInDomain domain (assignment.insert name value) := by
  grind [AssignmentInDomain]

private theorem matchArguments_inDomain {domain values : List String} {terms : List Term}
    {before after : Assignment} (valid : AssignmentInDomain domain before)
    (valuesInDomain : values ⊆ domain) (success : matchArguments before terms values = some after) :
    AssignmentInDomain domain after := by
  induction terms generalizing before values with
  | nil => cases values <;> simp_all [matchArguments]
  | cons term terms ih =>
    cases values with
    | nil => simp [matchArguments] at success
    | cons value values =>
      have ⟨valueInDomain, restInDomain⟩ := List.cons_subset.mp valuesInDomain
      cases term <;> grind [matchArguments, insertAssignment_inDomain]

private theorem foldl_preserves {α β : Type} {step : β → α → β} {invariant : β → Prop}
    (items : List α) {initial : β} (valid : invariant initial)
    (preserved : ∀ item ∈ items, ∀ accum, invariant accum → invariant (step accum item)) :
    invariant (items.foldl step initial) :=
  -- Relate the accumulator to Unit so the relation asserts only its invariant.
  List.foldl_rel (r := fun accum (_ : Unit) => invariant accum) (g := fun _ _ => ()) (b := ())
    valid (fun item present accum _ => preserved item present accum)

private theorem mem_tuples {facts : FactSet} {relation : String} {values : List String} :
    values ∈ facts.tuples relation ↔ (⟨relation, values⟩ : GroundAtom) ∈ facts := by
  simp only [F0.FactSet.tuples, List.mem_map, List.mem_filter, Std.HashSet.mem_toList, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨present, rfl⟩, rfl⟩
    exact present
  · exact fun present => ⟨_, ⟨present, rfl⟩, rfl⟩

private theorem joinAtoms_inDomain {facts : FactSet} {domain : List String} {atoms : List Q1.Atom}
    (valid : FactsInDomain domain facts) :
    ∀ assignment ∈ joinAtoms facts atoms, AssignmentInDomain domain assignment := by
  unfold joinAtoms
  apply foldl_preserves (invariant := fun assignments => ∀ a ∈ assignments, AssignmentInDomain domain a)
  · simp [AssignmentInDomain, Assignment.empty]
  · simp only [List.forall_mem_flatMap, List.forall_mem_filterMap]
    exact fun _ _ _ assigned before present values tuple _ matched =>
      matchArguments_inDomain (assigned before present) (valid _ (mem_tuples.mp tuple)) matched

private theorem completeAssignment_inDomain {domain binders : List String} {before : Assignment}
    (valid : AssignmentInDomain domain before) :
    ∀ assignment ∈ completeAssignment binders domain before, AssignmentInDomain domain assignment := by
  unfold completeAssignment
  apply foldl_preserves (invariant := fun assignments => ∀ a ∈ assignments, AssignmentInDomain domain a)
  · intro assignment present
    obtain rfl := List.mem_singleton.mp present
    exact valid
  · simp only [List.forall_mem_flatMap, List.forall_mem_map]
    exact fun _ _ _ assigned candidate present _ fromDomain =>
      insertAssignment_inDomain (assigned candidate present) fromDomain

/-!
Grounding a head keeps its relation name and gives one value per argument.
Variables get those values from the completed assignment. Constants get
them from the head itself, and `programDomain` includes names in rule atoms.
Together these facts give the relation, arity, and domain membership needed
to find each derived head in `candidateHeads`.
-/

private theorem mapM_shape {α β : Type} {f : α → Option β} {domain values : List β}
    {terms : List α} (supported : ∀ term ∈ terms, ∀ value, f term = some value → value ∈ domain)
    (success : terms.mapM f = some values) : values.length = terms.length ∧ values ⊆ domain := by
  induction terms generalizing values with
  | nil => simp_all
  | cons term rest ih =>
    simp only [List.mapM_cons] at success
    obtain ⟨value, first, left⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨tail, remaining, result⟩ := Option.bind_eq_some_iff.mp left
    have tailShape := ih (fun item present => supported item (List.mem_cons_of_mem _ present)) remaining
    simpa [← Option.some.inj result, tailShape.1, tailShape.2] using
      supported term (by simp) value first

private theorem groundAtom_shape {domain : List String} {assignment : Assignment}
    {atom : Q1.Atom} {ground : GroundAtom} (valid : AssignmentInDomain domain assignment)
    (constants : ∀ name, .constant name ∈ atom.arguments → name ∈ domain)
    (success : groundAtom assignment atom = some ground) :
    ground.relation = atom.relation ∧ ground.arguments.length = atom.arguments.length ∧
      ground.arguments ⊆ domain := by
  obtain ⟨values, evaluated, result⟩ := Option.bind_eq_some_iff.mp success
  rw [← Option.some.inj result]
  refine ⟨rfl, mapM_shape ?_ evaluated⟩
  intro term
  cases term <;> grind [Q1.Term.value, AssignmentInDomain]

private theorem constants_inProgramDomain {facts : FactSet} {atoms : List Q1.Atom}
    {atom : Q1.Atom} {name : String} (present : atom ∈ atoms)
    (constant : Term.constant name ∈ atom.arguments) : name ∈ programDomain facts atoms :=
  List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨atom, present, List.mem_filterMap.mpr ⟨Term.constant name, constant, rfl⟩⟩))

private theorem facts_inProgramDomain (facts : FactSet) (atoms : List Q1.Atom) :
    FactsInDomain (programDomain facts atoms) facts :=
  fun fact known _ present =>
    List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_eraseDups.mpr
      (List.mem_flatMap.mpr ⟨fact, Std.HashSet.mem_toList.mpr known, present⟩)))

private theorem facts_inProgramUniverse (facts : FactSet) (rules : List Rule) :
    FactSubset facts (programUniverse facts rules (programDomain facts (rules.flatMap Rule.atoms))) :=
  fun {atom} present => mem_programUniverse.mpr
    ⟨List.mem_append_left _ (List.mem_map_of_mem (Std.HashSet.mem_toList.mpr present)),
      facts_inProgramDomain facts _ atom present⟩

private theorem deriveHeads_supported (rules : List Rule) (initial facts : FactSet)
    (valid : FactsInDomain (programDomain initial (rules.flatMap Rule.atoms)) facts) :
    let domain := programDomain initial (rules.flatMap Rule.atoms)
    ∀ head ∈ deriveHeads rules domain facts, head ∈ programUniverse initial rules domain := by
  intro domain head derived
  simp only [deriveHeads, Rule.oneStepConsequences, List.mem_flatMap, List.mem_filterMap] at derived
  obtain ⟨rule, present, assignment, ⟨before, joined, extended⟩, grounded⟩ := derived
  have assigned : AssignmentInDomain domain assignment :=
    completeAssignment_inDomain (joinAtoms_inDomain valid before joined) assignment extended
  have headInProgram : rule.head ∈ rules.flatMap Rule.atoms :=
    List.mem_flatMap.mpr ⟨rule, present, by simp [Rule.atoms]⟩
  obtain ⟨relation, arity, names⟩ := groundAtom_shape assigned
    (fun _ constant => constants_inProgramDomain headInProgram constant) grounded
  refine mem_programUniverse.mpr ⟨?_, names⟩
  rw [relation, arity]
  exact List.mem_append_right _ (List.mem_map_of_mem headInProgram)

private theorem mem_insertMany_iff {facts : FactSet} {heads : List GroundAtom} {head : GroundAtom} :
    head ∈ facts.insertMany heads ↔ head ∈ facts ∨ head ∈ heads := by
  simp [Std.HashSet.mem_insertMany_list]

/-!
For leastness, fix the rules and domain and enlarge only the fact set. Every
old relation tuple is still available, so at each premise the same tuple
can extend the same assignment. After the join, binder completion and
grounding make the same choices available. The larger fact set therefore
derives every head the smaller one does.
-/

private theorem joinAtoms_mono {first second : FactSet} (included : FactSubset first second)
    (atoms : List Q1.Atom) : joinAtoms first atoms ⊆ joinAtoms second atoms := by
  unfold joinAtoms
  -- After each premise, the assignments from the first fold are in the second.
  apply List.foldl_rel (r := fun left right => left ⊆ right)
  · exact List.Subset.refl _
  · exact fun atom _ _ _ includedAssignments _ joined =>
      let ⟨assignment, assigned, matched⟩ := List.mem_flatMap.mp joined
      let ⟨values, tuple, success⟩ := List.mem_filterMap.mp matched
      List.mem_flatMap.mpr ⟨assignment, includedAssignments assigned,
        List.mem_filterMap.mpr ⟨values, mem_tuples.mpr (included (mem_tuples.mp tuple)), success⟩⟩

private theorem deriveHeads_mono {first second : FactSet} (included : FactSubset first second)
    (rules : List Rule) (domain : List String) :
    deriveHeads rules domain first ⊆ deriveHeads rules domain second := by
  simp only [deriveHeads, List.subset_def, List.mem_flatMap, Rule.oneStepConsequences,
    List.mem_filterMap]
  rintro _ ⟨rule, inProgram, assignment, ⟨before, joined, completed⟩, grounded⟩
  have stillJoined := joinAtoms_mono included rule.premises joined
  exact ⟨rule, inProgram, assignment, ⟨before, stillJoined, completed⟩, grounded⟩

/-!
At a stable round the current set already contains its own consequences.
In a growing round every new head belongs to the program universe, and
insertion removes at least one fact from the complement.
-/

/-- The least fact set containing the inputs and closed under the positive rules. -/
def materialize (facts : FactSet) (rules : List Rule) : FactSet :=
  let domain := programDomain facts (rules.flatMap Rule.atoms)
  let rec close (domain : List String)
      (isProgramDomain : domain = programDomain facts (rules.flatMap Rule.atoms))
      (current : FactSet) (valid : FactSubset current (programUniverse facts rules domain)) : FactSet :=
    let heads := deriveHeads rules domain current
    if stable : heads.all current.contains = true then
      current
    else
      let next := current.insertMany heads
      have supported : ∀ head ∈ heads, head ∈ programUniverse facts rules domain := by
        subst domain
        exact deriveHeads_supported rules facts current (fun _ present =>
          (mem_programUniverse.mp (valid present)).2)
      have nextValid : FactSubset next (programUniverse facts rules domain) :=
        fun {head} present => (mem_insertMany_iff.mp present).elim valid (supported head)
      close domain isProgramDomain next nextValid
  termination_by (programUniverse facts rules domain \ current).size
  decreasing_by
    exact complement_decrease supported (Bool.eq_false_of_ne_true stable)
  close domain rfl facts (facts_inProgramUniverse facts rules)

/-- Materialization is the least closed fact set extending the input over its program domain. -/
theorem materialize_isLeastClosed (facts : FactSet) (rules : List Rule) :
    let domain := programDomain facts (rules.flatMap Rule.atoms)
    let result := materialize facts rules
    FactSubset facts result ∧ ClosedUnder rules domain result ∧
      ∀ other, FactSubset facts other → ClosedUnder rules domain other → FactSubset result other := by
  intro domain result
  refine materialize.close.induct facts rules domain rfl (fun current valid =>
    let final := materialize.close facts rules domain rfl current valid
    FactSubset current final ∧ ClosedUnder rules domain final ∧
      ∀ other, FactSubset current other → ClosedUnder rules domain other → FactSubset final other)
    ?_ ?_ facts (facts_inProgramUniverse facts rules)
  · intro current valid heads stable
    erw [materialize.close.eq_def, dite_eq_left stable]
    exact ⟨fun known => known,
      fun head derived => Std.HashSet.mem_iff_contains.mpr (List.all_eq_true.mp stable head derived),
      fun _ included _ => included⟩
  · intro current valid heads grows next _ nextValid ih
    erw [materialize.close.eq_def, dite_eq_right grows]
    obtain ⟨keepsNext, isClosed, leastNext⟩ := ih
    refine ⟨fun known => keepsNext (mem_insertMany_iff.mpr (Or.inl known)), isClosed, ?_⟩
    intro other included closed
    exact leastNext other (fun {head} present =>
      (mem_insertMany_iff.mp present).elim included
        (fun derived => closed head (deriveHeads_mono included rules domain derived))) closed

end LogicDsl.D1
