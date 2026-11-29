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

private def matchArgument (assignment : Assignment) (argument : Term × String) : Option Assignment :=
  let (term, value) := argument
  match term with
  | .constant name => if name == value then some assignment else none
  | .variable name =>
    match assignment[name]? with
    | some previous => if previous == value then some assignment else none
    | none => some (assignment.insert name value)

private def matchArguments (assignment : Assignment) (terms : List Term)
    (values : List String) : Option Assignment :=
  if terms.length == values.length then
    (terms.zip values).foldlM matchArgument assignment
  else none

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
Each round adds heads and preserves every fact already known. The
program domain stays fixed across rounds, so every new tuple uses its
names. For a head of arity k over n names there are at most
n to the power k candidate tuples. Summing over the heads bounds the
number of strict growth rounds.
-/

/-- Sum the sizes of the tuple spaces for the given heads over the domain. -/
def headTupleBound (domain : List String) (heads : List Q1.Atom) : Nat :=
  (heads.map fun head => domain.length ^ head.arguments.length).sum

private def deriveHeads (rules : List Rule) (domain : List String) (facts : FactSet) :
    List GroundAtom :=
  rules.flatMap (·.oneStepConsequences facts domain)

/-- Add derived heads until the facts stop growing or the round budget runs out. -/
private def closeRules (rules : List Rule) (domain : List String) (facts : FactSet) :
    Nat → FactSet
  | 0 => facts
  | rounds + 1 =>
    let heads := deriveHeads rules domain facts
    if heads.all facts.contains then facts
    else closeRules rules domain (facts.insertMany heads) rounds

/-- The least fact set containing the inputs and closed under the positive rules. -/
def materialize (facts : FactSet) (rules : List Rule) : FactSet :=
  let domain := programDomain facts (rules.flatMap Rule.atoms)
  let bound := headTupleBound domain (rules.map Rule.head)
  closeRules rules domain facts bound

/-!
# Why materialization reaches the least fixed point

Fix the rules and the domain computed from the input. One round preserves
the current facts and adds the heads it derives. `FactSubset` compares sets
by which facts they contain. `ClosedUnder` says every head from another
round already belongs to the set. Such a round leaves membership
unchanged, which makes the set a fixed point.

To show that the round bound suffices, count the possible heads that are
still absent. Every round that adds a fact decreases this count. To show
leastness, take any closed set containing the input. Positive premises
that match the current facts also match that larger set. Since it is
closed, it contains the derived heads too. Induction shows that it
contains the result of every round.
-/

/-- Each fact in the first set also belongs to the second set. -/
def FactSubset (first second : FactSet) : Prop :=
  ∀ ⦃atom : GroundAtom⦄, atom ∈ first → atom ∈ second

/-- Every one-step rule consequence over the given domain already belongs to the facts. -/
def ClosedUnder (rules : List Rule) (domain : List String) (facts : FactSet) : Prop :=
  ∀ rule ∈ rules, ∀ head ∈ rule.oneStepConsequences facts domain, head ∈ facts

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
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  -- Equal lengths would mean that the newly inserted head passed the filter.
  intro sameLength
  simpa [derived] using (List.length_filter_eq_length_iff.mp sameLength) head pending

/-!
To obtain the candidate list, enumerate every tuple of the right arity over
the domain for each rule head. Each argument has one choice per domain name,
and arity zero contributes the one empty tuple. The list may include heads
a rule can never derive and may repeat a candidate. Its length still
matches `headTupleBound` and gives a sufficient round budget. The evaluator
computes that numerical bound without enumerating the candidates.
-/

private def domainTuples (domain : List String) : Nat → List (List String)
  | 0 => [[]]
  | arity + 1 => domain.flatMap fun value => (domainTuples domain arity).map (value :: ·)

private theorem domainTuples_length (domain : List String) (arity : Nat) :
    (domainTuples domain arity).length = domain.length ^ arity := by
  induction arity with
  | zero => rfl
  | succ arity ih =>
    simp [domainTuples, List.length_flatMap, List.map_const', ih, Nat.pow_succ, Nat.mul_comm]

private theorem mem_domainTuples {domain values : List String} (inDomain : values ⊆ domain) :
    values ∈ domainTuples domain values.length := by
  induction values with
  | nil => simp [domainTuples]
  | cons value rest ih =>
    exact List.mem_flatMap.mpr ⟨value, inDomain (by simp),
      List.mem_map.mpr ⟨rest, ih ((List.subset_cons_self value rest).trans inDomain), rfl⟩⟩

private def candidateHeads (domain : List String) (heads : List Q1.Atom) : List GroundAtom :=
  heads.flatMap fun head =>
    (domainTuples domain head.arguments.length).map (fun values => ⟨head.relation, values⟩)

private theorem candidateHeads_length (domain : List String) (heads : List Q1.Atom) :
    (candidateHeads domain heads).length = headTupleBound domain heads := by
  simp [candidateHeads, headTupleBound, List.length_flatMap, domainTuples_length]

/-!
We next show that rule evaluation uses only domain names. For a fact this
means each tuple entry is in the domain. For an assignment it means every
successful lookup returns a domain name. Matching can keep an old binding
or copy a value from a fact tuple. Completing an assignment can also pick
a name directly from the domain. Each operation preserves the assignment
condition when started with an empty assignment or one that already meets it.
-/

private def AssignmentInDomain (domain : List String) (assignment : Assignment) : Prop :=
  ∀ ⦃name value : String⦄, assignment[name]? = some value → value ∈ domain

private def FactsInDomain (domain : List String) (facts : FactSet) : Prop :=
  ∀ fact ∈ facts, fact.arguments ⊆ domain

private theorem emptyAssignment_inDomain (domain : List String) :
    AssignmentInDomain domain Assignment.empty := by
  simp [AssignmentInDomain, Assignment.empty]

private theorem insertAssignment_inDomain {domain : List String} {assignment : Assignment}
    {name value : String} (valid : AssignmentInDomain domain assignment) (inDomain : value ∈ domain) :
    AssignmentInDomain domain (assignment.insert name value) := by
  grind [AssignmentInDomain]

private theorem matchArgument_inDomain {domain : List String} {before after : Assignment}
    {argument : Term × String} (valid : AssignmentInDomain domain before)
    (valueInDomain : argument.2 ∈ domain) (success : matchArgument before argument = some after) :
    AssignmentInDomain domain after := by
  rcases argument with ⟨term, value⟩
  cases term <;> grind [matchArgument, insertAssignment_inDomain]

private theorem foldMatches_inDomain {domain : List String} {arguments : List (Term × String)}
    {before after : Assignment} (valid : AssignmentInDomain domain before)
    (valuesInDomain : ∀ argument ∈ arguments, argument.2 ∈ domain)
    (success : arguments.foldlM matchArgument before = some after) :
    AssignmentInDomain domain after := by
  induction arguments generalizing before with
  | nil => grind
  | cons arg rest ih =>
    simp only [List.foldlM_cons] at success
    obtain ⟨next, matched, remaining⟩ := Option.bind_eq_some_iff.mp success
    exact ih (matchArgument_inDomain valid (valuesInDomain arg (by simp)) matched)
      (fun argument present => valuesInDomain argument (List.mem_cons_of_mem _ present)) remaining

private theorem matchArguments_inDomain {domain values : List String} {terms : List Term}
    {before after : Assignment} (valid : AssignmentInDomain domain before)
    (valuesInDomain : values ⊆ domain) (success : matchArguments before terms values = some after) :
    AssignmentInDomain domain after := by
  unfold matchArguments at success
  split at success
  · exact foldMatches_inDomain valid (fun argument present =>
      valuesInDomain (List.of_mem_zip present).2) success
  · contradiction

private theorem foldl_preserves {α β : Type} {step : β → α → β} {invariant : β → Prop}
    (items : List α) {initial : β} (valid : invariant initial)
    (preserved : ∀ item ∈ items, ∀ accum, invariant accum → invariant (step accum item)) :
    invariant (items.foldl step initial) :=
  -- Relate the accumulator to Unit so the relation asserts only its invariant.
  List.foldl_rel (r := fun accum (_ : Unit) => invariant accum) (g := fun _ _ => ()) (b := ())
    valid (fun item present accum _ => preserved item present accum)

private theorem tuple_inDomain {facts : FactSet} {domain values : List String} {relation : String}
    (valid : FactsInDomain domain facts) (present : values ∈ facts.tuples relation) :
    values ⊆ domain := by
  unfold F0.FactSet.tuples at present
  obtain ⟨fact, member, rfl⟩ := List.mem_map.mp present
  exact valid fact (Std.HashSet.mem_toList.mp (List.mem_filter.mp member).1)

private theorem joinAtoms_inDomain {facts : FactSet} {domain : List String} {atoms : List Q1.Atom}
    (valid : FactsInDomain domain facts) :
    ∀ assignment ∈ joinAtoms facts atoms, AssignmentInDomain domain assignment := by
  unfold joinAtoms
  apply foldl_preserves (invariant := fun assignments => ∀ a ∈ assignments, AssignmentInDomain domain a)
  · simp [emptyAssignment_inDomain]
  · simp only [List.forall_mem_flatMap, List.forall_mem_filterMap]
    exact fun _ _ _ assigned before present values tuple _ matched =>
      matchArguments_inDomain (assigned before present) (tuple_inDomain valid tuple) matched

private theorem completeAssignment_inDomain {domain binders : List String} {before : Assignment}
    (valid : AssignmentInDomain domain before) :
    ∀ assignment ∈ completeAssignment binders domain before, AssignmentInDomain domain assignment := by
  unfold completeAssignment
  apply foldl_preserves (invariant := fun assignments => ∀ a ∈ assignments, AssignmentInDomain domain a)
  · simpa using valid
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

private theorem oneStepConsequences_shape {rule : Rule} {facts : FactSet} {domain : List String}
    {head : GroundAtom} (valid : FactsInDomain domain facts)
    (constants : ∀ name, Term.constant name ∈ rule.head.arguments → name ∈ domain)
    (derived : head ∈ rule.oneStepConsequences facts domain) :
    head.relation = rule.head.relation ∧ head.arguments.length = rule.head.arguments.length ∧
      head.arguments ⊆ domain := by
  unfold Rule.oneStepConsequences at derived
  obtain ⟨assignment, completed, grounded⟩ := List.mem_filterMap.mp derived
  obtain ⟨before, joined, extended⟩ := List.mem_flatMap.mp completed
  exact groundAtom_shape
    (completeAssignment_inDomain (joinAtoms_inDomain valid before joined) assignment extended)
    constants grounded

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

private theorem deriveHeads_shape {rules : List Rule} {initial facts : FactSet} {head : GroundAtom}
    (valid : FactsInDomain (programDomain initial (rules.flatMap Rule.atoms)) facts)
    (derived : head ∈ deriveHeads rules (programDomain initial (rules.flatMap Rule.atoms)) facts) :
    ∃ rule ∈ rules, head.relation = rule.head.relation ∧
      head.arguments.length = rule.head.arguments.length ∧
      head.arguments ⊆ programDomain initial (rules.flatMap Rule.atoms) := by
  obtain ⟨rule, present, fired⟩ := List.mem_flatMap.mp derived
  exact ⟨rule, present, oneStepConsequences_shape valid
    (fun _ constant => constants_inProgramDomain
      (List.mem_flatMap.mpr ⟨rule, present, by simp [Rule.atoms]⟩) constant) fired⟩

private theorem deriveHeads_supported (rules : List Rule) (initial facts : FactSet)
    (valid : FactsInDomain (programDomain initial (rules.flatMap Rule.atoms)) facts) :
    let domain := programDomain initial (rules.flatMap Rule.atoms)
    deriveHeads rules domain facts ⊆ candidateHeads domain (rules.map Rule.head) := by
  intro domain head derived
  obtain ⟨rule, present, relation, arity, names⟩ := deriveHeads_shape valid derived
  exact List.mem_flatMap.mpr ⟨rule.head, List.mem_map_of_mem present,
    List.mem_map.mpr ⟨head.arguments, by simpa only [arity] using mem_domainTuples names,
      by cases head; simp_all⟩⟩

private theorem mem_insertMany_iff {facts : FactSet} {heads : List GroundAtom} {head : GroundAtom} :
    head ∈ facts.insertMany heads ↔ head ∈ facts ∨ head ∈ heads := by
  simp [Std.HashSet.mem_insertMany_list]

/-!
The initial facts use names from `programDomain` by construction. After a
round, old facts still satisfy that condition and every inserted head does
too. Since `closeRules` derives heads from all rules together, closure
for that list is equivalent to closure for each rule separately.
-/

private theorem deriveHeads_preserves (rules : List Rule) (initial facts : FactSet)
    (valid : FactsInDomain (programDomain initial (rules.flatMap Rule.atoms)) facts) :
    let domain := programDomain initial (rules.flatMap Rule.atoms)
    FactsInDomain domain (facts.insertMany (deriveHeads rules domain facts)) := by
  intro domain fact known
  exact (mem_insertMany_iff.mp known).elim (valid fact) fun derived =>
    match deriveHeads_shape valid derived with
    | ⟨_, _, _, _, names⟩ => names

private theorem closedUnder_iff {rules : List Rule} {domain : List String} {facts : FactSet} :
    ClosedUnder rules domain facts ↔ ∀ head ∈ deriveHeads rules domain facts, head ∈ facts := by
  grind [ClosedUnder, deriveHeads]

/-!
The remaining round budget must cover the number of missing candidates.
At zero rounds every candidate is already present. With rounds left,
`closeRules` either confirms closure directly or adds a head and decreases
the missing count. The domain condition ensures that the same candidate
list applies at every round.
-/

private theorem closeRules_closed (rules : List Rule) (initial : FactSet) :
    let domain := programDomain initial (rules.flatMap Rule.atoms)
    let candidates := candidateHeads domain (rules.map Rule.head)
    ∀ (facts : FactSet) (bound : Nat), FactsInDomain domain facts →
      (missingHeads candidates facts).length ≤ bound →
      ClosedUnder rules domain (closeRules rules domain facts bound) := by
  intro domain candidates facts bound valid enough
  apply closedUnder_iff.mpr
  have supported (current : FactSet) (inDomain : FactsInDomain domain current) :
      deriveHeads rules domain current ⊆ candidates :=
    deriveHeads_supported rules initial current inDomain
  induction bound generalizing facts with
  | zero =>
    intro head derived
    have empty : missingHeads candidates facts = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    by_cases member : head ∈ facts
    · exact member
    · have pending : head ∈ missingHeads candidates facts := by
        simp [missingHeads, member, supported facts valid derived]
      simp [empty] at pending
  | succ bound ih =>
    by_cases stable : (deriveHeads rules domain facts).all facts.contains = true
    · simpa [closeRules, stable, Std.HashSet.contains_iff_mem] using List.all_eq_true.mp stable
    · have decrease := missingHeads_decrease (supported facts valid) (Bool.eq_false_of_ne_true stable)
      -- Inserting a head spends one round and removes at least one missing candidate.
      have nextEnough :
          (missingHeads candidates (facts.insertMany (deriveHeads rules domain facts))).length ≤ bound := by
        omega
      simpa [closeRules, stable] using
        ih _ (deriveHeads_preserves rules initial facts valid) nextEnough

private theorem materialize_closed (facts : FactSet) (rules : List Rule) :
    let domain := programDomain facts (rules.flatMap Rule.atoms)
    ClosedUnder rules domain (materialize facts rules) := by
  intro domain
  apply closeRules_closed rules facts facts _ (facts_inProgramDomain facts _)
  simpa only [missingHeads, candidateHeads_length] using
    List.length_filter_le (fun head => !facts.contains head) (candidateHeads domain (rules.map Rule.head))

/-!
For leastness, fix the rules and domain and enlarge only the fact set. Every
old relation tuple is still available, so at each premise the same tuple
can extend the same assignment. After the join, binder completion and
grounding make the same choices available. The larger fact set therefore
derives every head the smaller one does.
-/

private theorem tuples_mono {first second : FactSet} (included : FactSubset first second)
    (relation : String) : first.tuples relation ⊆ second.tuples relation := by
  grind [F0.FactSet.tuples, FactSubset]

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
        List.mem_filterMap.mpr ⟨values, tuples_mono included atom.relation tuple, success⟩⟩

private theorem deriveHeads_mono {first second : FactSet} (included : FactSubset first second)
    (rules : List Rule) (domain : List String) :
    deriveHeads rules domain first ⊆ deriveHeads rules domain second := by
  simp only [deriveHeads, List.subset_def, List.mem_flatMap, Rule.oneStepConsequences,
    List.mem_filterMap]
  rintro _ ⟨rule, inProgram, assignment, ⟨before, joined, completed⟩, grounded⟩
  have stillJoined := joinAtoms_mono included rule.premises joined
  exact ⟨rule, inProgram, assignment, ⟨before, stillJoined, completed⟩, grounded⟩

/-!
The final theorem combines three claims. The input stays included because
insertion keeps existing facts. Closure is `materialize_closed`. For
leastness, start inside any closed superset of the input, using the same
domain throughout. By monotonicity, a head derived from the current facts
is also derivable in that superset, so closure guarantees it is already
there. Induction over the rounds carries both inclusion arguments through
the whole loop.
-/

private theorem closeRules_extends (rules : List Rule) (domain : List String)
    (facts : FactSet) (bound : Nat) : FactSubset facts (closeRules rules domain facts bound) := by
  intro atom known
  induction bound generalizing facts with
  | zero => exact known
  | succ bound ih =>
    by_cases stable : (deriveHeads rules domain facts).all facts.contains = true
    · simpa [closeRules, stable] using known
    · simpa [closeRules, stable] using
        ih _ (mem_insertMany_iff.mpr (Or.inl known))

private theorem closeRules_subset {rules : List Rule} {domain : List String}
    {facts other : FactSet} (included : FactSubset facts other)
    (closed : ClosedUnder rules domain other) (bound : Nat) :
    FactSubset (closeRules rules domain facts bound) other := by
  induction bound generalizing facts with
  | zero => exact included
  | succ bound ih =>
    by_cases stable : (deriveHeads rules domain facts).all facts.contains = true
    · simpa [closeRules, stable] using included
    · have nextIncluded : FactSubset (facts.insertMany (deriveHeads rules domain facts)) other := by
        intro atom present
        rcases mem_insertMany_iff.mp present with known | derived
        · exact included known
        · exact closedUnder_iff.mp closed atom (deriveHeads_mono included rules domain derived)
      simpa [closeRules, stable] using ih nextIncluded

/-- Materialization is the least closed fact set extending the input over its program domain. -/
theorem materialize_isLeastClosed (facts : FactSet) (rules : List Rule) :
    let domain := programDomain facts (rules.flatMap Rule.atoms)
    let result := materialize facts rules
    FactSubset facts result ∧ ClosedUnder rules domain result ∧
      ∀ other, FactSubset facts other → ClosedUnder rules domain other → FactSubset result other := by
  intro domain result
  exact ⟨closeRules_extends rules domain facts _, materialize_closed facts rules,
    fun _ included closed => closeRules_subset included closed _⟩

end LogicDsl.D1
