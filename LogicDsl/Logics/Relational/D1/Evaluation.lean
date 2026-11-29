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

To show that the loop terminates, count the possible heads that are
still absent. Every round that adds a fact decreases this count. To show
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
Suppose we have a list of candidates containing every head a round can
derive. Inserting the derived heads cannot make an existing fact absent.
If the round adds a fact, at least one entry also disappears from the list
of missing heads. Thus the length of that list strictly decreases.
-/

private def missingHeads (candidates : List GroundAtom) (facts : FactSet) : List GroundAtom :=
  candidates.filter fun head => !facts.contains head

private theorem missingHeads_decrease {candidates heads : List GroundAtom} {facts : FactSet}
    (supported : heads ⊆ candidates) (grows : heads.all facts.contains = false) :
    (missingHeads candidates (facts.insertMany heads)).length < (missingHeads candidates facts).length := by
  obtain ⟨head, derived, absent⟩ := List.all_eq_false.mp grows
  have pending : head ∈ missingHeads candidates facts := by
    simp [missingHeads, supported derived, absent]
  -- An entry still missing after insertion was also missing before it.
  have filterAgain : missingHeads candidates (facts.insertMany heads) =
      (missingHeads candidates facts).filter (fun atom => !(facts.insertMany heads).contains atom) := by
    simp only [missingHeads, List.filter_filter]
    apply List.filter_congr
    grind
  rw [filterAgain]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨head, pending, by simp [derived]⟩

/-!
To obtain the candidate list, enumerate every tuple of the right arity over
the domain for each rule head. Each argument has one choice per domain name,
and arity zero contributes the one empty tuple. The list may include heads
a rule can never derive and may repeat a candidate. When a candidate
is inserted, all its occurrences disappear from the missing list.
-/

private def domainTuples (domain : List String) : Nat → List (List String)
  | 0 => [[]]
  | arity + 1 => domain.flatMap fun value => (domainTuples domain arity).map (value :: ·)

private theorem mem_domainTuples {domain values : List String} {arity : Nat} :
    values ∈ domainTuples domain arity ↔ values.length = arity ∧ values ⊆ domain := by
  induction arity generalizing values with
  | zero => cases values <;> simp [domainTuples]
  | succ arity ih => cases values <;> simp [domainTuples, ih, and_assoc, and_left_comm, and_comm]

private def candidateHeads (domain : List String) (heads : List Q1.Atom) : List GroundAtom :=
  heads.flatMap fun head =>
    (domainTuples domain head.arguments.length).map (fun values => ⟨head.relation, values⟩)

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

private theorem deriveHeads_supported (rules : List Rule) (initial facts : FactSet)
    (valid : FactsInDomain (programDomain initial (rules.flatMap Rule.atoms)) facts) :
    let domain := programDomain initial (rules.flatMap Rule.atoms)
    ∀ head ∈ deriveHeads rules domain facts,
      head ∈ candidateHeads domain (rules.map Rule.head) ∧ head.arguments ⊆ domain := by
  intro domain head derived
  simp only [deriveHeads, Rule.oneStepConsequences, List.mem_flatMap, List.mem_filterMap] at derived
  obtain ⟨rule, present, assignment, ⟨before, joined, extended⟩, grounded⟩ := derived
  have assigned : AssignmentInDomain domain assignment :=
    completeAssignment_inDomain (joinAtoms_inDomain valid before joined) assignment extended
  have headInProgram : rule.head ∈ rules.flatMap Rule.atoms :=
    List.mem_flatMap.mpr ⟨rule, present, by simp [Rule.atoms]⟩
  obtain ⟨relation, arity, names⟩ := groundAtom_shape assigned
    (fun _ constant => constants_inProgramDomain headInProgram constant) grounded
  exact ⟨List.mem_flatMap.mpr ⟨rule.head, List.mem_map_of_mem present,
    List.mem_map.mpr ⟨head.arguments, mem_domainTuples.mpr ⟨arity, names⟩,
      by cases head; simp_all⟩⟩, names⟩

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
The loop returns a fact set with proofs of three properties. At a stable
round the current set already contains its own consequences. In a growing
round the new heads fit the fixed domain, and insertion reduces the number
of missing candidates. The recursive result is closed, extends the current
facts, and stays inside any closed set that contains them.
-/

private def IsLeastClosedExtension (rules : List Rule) (domain : List String)
    (input result : FactSet) : Prop :=
  FactSubset input result ∧ ClosedUnder rules domain result ∧
    ∀ other, FactSubset input other → ClosedUnder rules domain other → FactSubset result other

private def materializeWithProof (facts : FactSet) (rules : List Rule) :
    {result : FactSet // IsLeastClosedExtension rules
      (programDomain facts (rules.flatMap Rule.atoms)) facts result} :=
  let domain := programDomain facts (rules.flatMap Rule.atoms)
  let rec close (domain : List String)
      (isProgramDomain : domain = programDomain facts (rules.flatMap Rule.atoms))
      (current : FactSet) (valid : FactsInDomain domain current) :
      {result : FactSet // IsLeastClosedExtension rules domain current result} :=
    let heads := deriveHeads rules domain current
    if stable : heads.all current.contains = true then
      ⟨current, fun known => known,
        fun head derived => Std.HashSet.mem_iff_contains.mpr (List.all_eq_true.mp stable head derived),
        fun _ included _ => included⟩
    else
      let next := current.insertMany heads
      have supported : ∀ head ∈ heads,
          head ∈ candidateHeads domain (rules.map Rule.head) ∧ head.arguments ⊆ domain := by
        subst domain
        exact deriveHeads_supported rules facts current valid
      have nextValid : FactsInDomain domain next :=
        fun head present => (mem_insertMany_iff.mp present).elim (valid head)
          (fun derived => (supported head derived).2)
      let reached := close domain isProgramDomain next nextValid
      ⟨reached.val,
        fun known => reached.property.1 (mem_insertMany_iff.mpr (Or.inl known)),
        reached.property.2.1,
        fun other included closed =>
          reached.property.2.2 other
            (fun {head} present => (mem_insertMany_iff.mp present).elim included
              (fun derived => closed head (deriveHeads_mono included rules domain derived)))
            closed⟩
  termination_by (missingHeads (candidateHeads domain (rules.map Rule.head)) current).length
  decreasing_by
    exact missingHeads_decrease
      (fun head derived => (supported head derived).1)
      (Bool.eq_false_of_ne_true stable)
  close domain rfl facts (facts_inProgramDomain facts _)

/-- The least fact set containing the inputs and closed under the positive rules. -/
def materialize (facts : FactSet) (rules : List Rule) : FactSet :=
  (materializeWithProof facts rules).val

/-- Materialization is the least closed fact set extending the input over its program domain. -/
theorem materialize_isLeastClosed (facts : FactSet) (rules : List Rule) :
    let domain := programDomain facts (rules.flatMap Rule.atoms)
    let result := materialize facts rules
    FactSubset facts result ∧ ClosedUnder rules domain result ∧
      ∀ other, FactSubset facts other → ClosedUnder rules domain other → FactSubset result other :=
  (materializeWithProof facts rules).property

end LogicDsl.D1
