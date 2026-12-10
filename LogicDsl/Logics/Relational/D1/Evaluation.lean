import LogicDsl.Logics.Relational.D1.AbstractSyntax
import LogicDsl.Logics.Relational.Q1.Evaluation
import Std.Data.HashSet.Lemmas
import Std.Data.ExtHashMap.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
To apply a rule we need the assignments that make all its premises
true. Consider a round in which the edge from a to b and the path from
b to c are known. Matching Edge(x, y) to that edge assigns a to x and
b to y. Matching Reach(y, z) must now use a tuple starting at b. The
path to c supplies z, giving Reach(a, c) when we substitute into the
head. Here the letters a, b, and c denote object names.

The evaluator starts with one empty assignment and extends each
surviving assignment one premise at a time. A constant or a previously
assigned variable imposes an equality test. A fresh variable takes its
value from the tuple.
-/

namespace LogicDsl.D1

open LogicDsl.F0 (FactSet GroundAtom)
open LogicDsl.Q1 (Assignment Term)

/-- Names in the input facts or in any rule atom, each listed once. -/
def programDomain (facts : FactSet) (atoms : List Q1.Atom) : List String
    :=
  let ruleConstants := atoms.flatMap fun atom =>
    atom.arguments.filterMap fun
      | .constant name => some name
      | .variable _ => none
  (Q1.activeDomain facts ++ ruleConstants).eraseDups

private def matchArguments (assignment : Assignment) : List Term → List
    String → Option Assignment
  | [], [] => some assignment
  | term :: terms, value :: values => do
    let next ← match term with
      | .constant name =>
        if name == value then some assignment else none
      | .variable name =>
        match assignment[name]? with
        | some previous =>
          if previous == value then some assignment else none
        | none => some (assignment.insert name value)
    matchArguments next terms values
  | _, _ => none

/--
The partial assignments that match every atom against the given facts.
-/
def joinAtoms (facts : FactSet) (atoms : List Q1.Atom) : List Assignment
    :=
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
    assignments.flatMap fun candidate => domain.map (candidate.insert
      name)

/--
Substitute values for an atom's variables, if the assignment supplies
them all.
-/
def groundAtom (assignment : Assignment) (atom : Q1.Atom) : Option
    GroundAtom := do
  let arguments ← atom.arguments.mapM (Q1.Term.value assignment)
  return ⟨atom.relation, arguments⟩

/--
Heads derived in one round from the given fact set over the fixed
domain.
-/
def Rule.oneStepConsequences (rule : Rule) (facts : FactSet) (domain :
    List String) : List GroundAtom :=
  let partialAssignments := joinAtoms facts rule.premises
  let assignments := partialAssignments.flatMap (completeAssignment
    rule.binders domain)
  assignments.filterMap fun assignment => groundAtom assignment
    rule.head

/-!
For a head of arity k over n names there are at most n to the power k
candidate tuples. Summing over the heads bounds the number of new
facts. D2 will use this bound to limit the rounds at each level.
-/

/--
Sum the sizes of the tuple spaces for the given heads over the domain.
-/
def headTupleBound (domain : List String) (heads : List Q1.Atom) : Nat
    :=
  (heads.map fun head => domain.length ^ head.arguments.length).sum

/-!
How many rounds does a path need? Start with the three edges from a to
b, b to c, and c to d, and an empty Reach relation. All rules in a
round read the same facts. The first round copies the three edges into
Reach. The second keeps those paths and adds (a,c) and (b,d). Only the
third can use (b,d) with the edge from a to b to add (a,d). The fourth
adds nothing. Materialization means keeping the consequences until we
reach such a stable set.
-/

private def deriveHeads (rules : List Rule) (domain : List String)
    (facts : FactSet) :
    List GroundAtom :=
  rules.flatMap (·.oneStepConsequences facts domain)

/-!
# Why materialization reaches the least fixed point

Fix the rules and the domain computed from the input. One round
preserves the current facts and adds the heads it derives. `FactSubset`
compares sets by which facts they contain. `ClosedUnder` says every head
from another round already belongs to the set. Such a round leaves
membership unchanged, which makes the set a fixed point.

The loop stops when every derived head is already present. Otherwise
it inserts the heads and recurses. To justify that call, form a finite
universe by pairing each known relation and arity with every tuple of
that arity over the domain. Count how many of these possible facts are
still missing. Every growing round decreases this count. To show
leastness, take any closed set containing the input. Positive premises
that match the current facts also match that larger set. Since it is
closed, it contains the derived heads too. Induction shows that it
contains the result of every round.
-/

/-- Each fact in the first set also belongs to the second set. -/
def FactSubset (first second : FactSet) : Prop :=
  ∀ {atom : GroundAtom}, atom ∈ first → atom ∈ second

/--
Every one-step rule consequence over the given domain already belongs to
the facts.
-/
def ClosedUnder (rules : List Rule) (domain : List String) (facts :
    FactSet) : Prop :=
  ∀ head ∈ deriveHeads rules domain facts, head ∈ facts

/-!
The loop computes its measure from its current input. We will show
that the universe computed after an insertion fits inside the old one.
Under that assumption a round can only shrink the set of facts still
absent from its universe. In a growing round, one derived head also
disappears from the complement. Restoring that head still gives a
subset of the old complement, so the new complement's size strictly
decreases.
-/

private theorem complement_decrease {space nextSpace facts : FactSet}
    {heads : List GroundAtom}
    (spaceShrinks : FactSubset nextSpace space) (supported : ∀ head ∈
      heads, head ∈ space)
    (grows : heads.all facts.contains = false) :
    (nextSpace \ facts.insertMany heads).size < (space \ facts).size :=
      by
  obtain ⟨head, derived, absent⟩ := List.all_eq_false.mp grows
  have goesAway : head ∉ nextSpace \ facts.insertMany heads := by
    simp [Std.HashSet.mem_insertMany_list, derived]
  -- Restoring the removed head still gives a subset of the old
  -- complement.
  have fits : FactSubset ((nextSpace \ facts.insertMany heads).insert
    head) (space \ facts) := by
    grind [FactSubset, Std.HashSet.mem_diff_iff,
      Std.HashSet.mem_iff_contains]
  have smaller : ((nextSpace \ facts.insertMany heads).insert head).size
    ≤ (space \ facts).size := by
    rw [← Std.HashSet.size_inter_eq_size_left (fun _ => fits)]
    exact Std.HashSet.size_inter_le_size_right
  rwa [Std.HashSet.size_insert, ite_eq_right goesAway, ←
    Nat.lt_iff_add_one_le] at smaller

/-!
The universe includes each relation and arity pair appearing in the
known facts or in any rule atom. For each pair it contains every tuple
of that arity over the supplied domain. Arity zero contributes the empty
tuple. A set keeps just one copy of each ground fact.
-/

private def domainTuples (domain : List String) : Nat → List (List
    String)
  | 0 => [[]]
  | arity + 1 => domain.flatMap fun value => (domainTuples domain
    arity).map (value :: ·)

private theorem mem_domainTuples {domain values : List String} {arity :
    Nat} :
    values ∈ domainTuples domain arity ↔ values.length = arity ∧ values
      ⊆ domain := by
  induction arity generalizing values with
  | zero => cases values <;> simp [domainTuples]
  | succ arity ih => cases values <;> simp [domainTuples, ih, and_assoc,
    and_left_comm, and_comm]

private def programSignatures (facts : FactSet) (atoms : List Q1.Atom) :
    List (String × Nat) :=
  (facts.toList.map fun fact => (fact.relation, fact.arguments.length))
    ++
    (atoms.map fun atom => (atom.relation, atom.arguments.length))

private def programUniverse (facts : FactSet) (rules : List Rule)
    (domain : List String) : FactSet :=
  Std.HashSet.ofList ((programSignatures facts (rules.flatMap
    Rule.atoms)).flatMap
    fun (relation, arity) => (domainTuples domain arity).map (fun values
      => ⟨relation, values⟩))

private theorem mem_programUniverse {facts : FactSet} {rules : List
    Rule} {domain : List String}
    {atom : GroundAtom} :
    atom ∈ programUniverse facts rules domain ↔
      (atom.relation, atom.arguments.length) ∈ programSignatures facts
        (rules.flatMap Rule.atoms) ∧
        atom.arguments ⊆ domain := by
  simp only [programUniverse, Std.HashSet.mem_ofList,
    List.contains_iff_mem,
    List.mem_flatMap, List.mem_map, mem_domainTuples]
  exact ⟨fun ⟨⟨_, _⟩, signature, _, ⟨arity, names⟩, rfl⟩ =>
    ⟨by simpa [arity] using signature, names⟩,
    fun ⟨signature, names⟩ =>
      ⟨_, signature, _, ⟨rfl, names⟩, by cases atom; rfl⟩⟩

/-!
We next show that rule evaluation uses only domain names. For a fact
this means each tuple entry is in the domain. For an assignment it means
every successful lookup returns a domain name. Matching can keep an old
binding or copy a value from a fact tuple. Completing an assignment can
also pick a name directly from the domain. Each operation preserves the
assignment condition when started with an empty assignment or one that
already meets it.
-/

private def AssignmentInDomain (domain : List String) (assignment :
    Assignment) : Prop :=
  ∀ {name value : String}, assignment[name]? = some value → value ∈
    domain

private theorem matchArguments_inDomain {domain values : List String}
    {terms : List Term}
    {before after : Assignment} (valid : AssignmentInDomain domain
      before)
    (valuesInDomain : values ⊆ domain) (success : matchArguments before
      terms values = some after) :
    AssignmentInDomain domain after := by
  induction terms generalizing before values with
  | nil => cases values <;> simp_all [matchArguments]
  | cons term terms ih =>
    cases values with
    | nil => simp [matchArguments] at success
    | cons value values =>
      have ⟨valueInDomain, restInDomain⟩ := List.cons_subset.mp
        valuesInDomain
      cases term <;> grind [matchArguments, AssignmentInDomain]

private theorem mem_tuples {facts : FactSet} {relation : String} {values
    : List String} :
    values ∈ facts.tuples relation ↔ (⟨relation, values⟩ : GroundAtom) ∈
      facts := by
  simp only [F0.FactSet.tuples, List.mem_map, List.mem_filter,
    Std.HashSet.mem_toList, beq_iff_eq]
  grind [cases GroundAtom]

private theorem joinAtoms_inDomain {facts : FactSet} {domain : List
    String} {atoms : List Q1.Atom}
    (valid : ∀ atom ∈ facts, atom.arguments ⊆ domain) :
    ∀ assignment ∈ joinAtoms facts atoms, AssignmentInDomain domain
      assignment := by
  unfold joinAtoms
  apply List.foldlRecOn (motive := fun assignments => ∀ a ∈ assignments,
    AssignmentInDomain domain a)
  · simp [AssignmentInDomain, Assignment.empty]
  · simp only [List.forall_mem_flatMap, List.forall_mem_filterMap]
    grind only [mem_tuples, matchArguments_inDomain]

private theorem completeAssignment_inDomain {domain choices binders :
    List String} {before : Assignment}
    (included : choices ⊆ domain) (valid : AssignmentInDomain domain
      before) :
    ∀ assignment ∈ completeAssignment binders choices before,
      AssignmentInDomain domain assignment := by
  unfold completeAssignment
  apply List.foldlRecOn (motive := fun assignments => ∀ a ∈ assignments,
    AssignmentInDomain domain a)
  · simpa only [List.forall_mem_singleton, AssignmentInDomain] using
    @valid
  · simp only [List.forall_mem_flatMap, List.forall_mem_map]
    grind [AssignmentInDomain]

/-!
Grounding a head keeps its relation name and gives one value per
argument. Variables get those values from the completed assignment.
Constants get them from the head itself, and `programDomain` includes
names in rule atoms. Together these facts place each derived head in the
program universe.
-/

private theorem mapM_shape {α β : Type} {f : α → Option β} {domain
    values : List β}
    {terms : List α} (supported : ∀ term ∈ terms, ∀ value, f term = some
      value → value ∈ domain)
    (success : terms.mapM f = some values) : values.length =
      terms.length ∧ values ⊆ domain := by
  induction terms generalizing values with
  | nil => simp_all
  | cons term rest ih =>
    simp only [List.mapM_cons, Bind.bind,
      Option.bind_eq_some_iff] at success
    obtain ⟨value, first, tail, remaining, result⟩ := success
    have tailShape := ih (fun item present => supported item
      (List.mem_cons_of_mem _ present)) remaining
    simpa [← Option.some.inj result, tailShape.1, tailShape.2] using
      supported term (by simp) value first

private theorem groundAtom_shape {domain : List String} {assignment :
    Assignment}
    {atom : Q1.Atom} {ground : GroundAtom} (valid : AssignmentInDomain
      domain assignment)
    (constants : ∀ name, .constant name ∈ atom.arguments → name ∈
      domain)
    (success : groundAtom assignment atom = some ground) :
    ground.relation = atom.relation ∧ ground.arguments.length =
      atom.arguments.length ∧
      ground.arguments ⊆ domain := by
  obtain ⟨values, evaluated, result⟩ := Option.bind_eq_some_iff.mp
    success
  rw [← Option.some.inj result]
  refine ⟨rfl, mapM_shape ?_ evaluated⟩
  intro term
  cases term <;> grind [Q1.Term.value, AssignmentInDomain]

private theorem mem_programDomain {facts : FactSet} {atoms : List
    Q1.Atom} {name : String} :
    name ∈ programDomain facts atoms ↔
      (∃ fact ∈ facts, name ∈ fact.arguments) ∨ ∃ atom ∈ atoms,
        Term.constant name ∈ atom.arguments := by
  simp only [programDomain, Q1.activeDomain, List.mem_eraseDups,
    List.mem_append, List.mem_flatMap,
    Std.HashSet.mem_toList, List.mem_filterMap]
  grind [cases Term]

private theorem deriveHeads_supported (rules : List Rule) (facts :
    FactSet)
    (domain : List String) :
    let names := domain ++ programDomain facts (rules.flatMap
      Rule.atoms)
    ∀ head ∈ deriveHeads rules domain facts, head ∈ programUniverse
      facts rules names := by
  intro names head derived
  simp only [deriveHeads, Rule.oneStepConsequences, List.mem_flatMap,
    List.mem_filterMap] at derived
  obtain ⟨rule, present, assignment, ⟨before, joined, extended⟩,
    grounded⟩ := derived
  have tupleNames : ∀ fact ∈ facts, fact.arguments ⊆ names :=
    fun fact known _ member =>
    List.mem_append_right _ (mem_programDomain.mpr (Or.inl ⟨fact, known,
      member⟩))
  have assigned : AssignmentInDomain names assignment :=
    completeAssignment_inDomain (fun _ member => List.mem_append_left _
      member)
      (joinAtoms_inDomain tupleNames before joined) assignment extended
  have headInProgram : rule.head ∈ rules.flatMap Rule.atoms :=
    List.mem_flatMap.mpr ⟨rule, present, by simp [Rule.atoms]⟩
  obtain ⟨relation, arity, namesInDomain⟩ := groundAtom_shape assigned
    (fun _ constant => List.mem_append_right _
      (mem_programDomain.mpr (Or.inr ⟨rule.head, headInProgram,
        constant⟩))) grounded
  refine mem_programUniverse.mpr ⟨?_, namesInDomain⟩
  rw [relation, arity]
  exact List.mem_append_right _ (List.mem_map_of_mem headInProgram)

private theorem mem_insertMany_iff {facts : FactSet} {heads : List
    GroundAtom} {head : GroundAtom} :
    head ∈ facts.insertMany heads ↔ head ∈ facts ∨ head ∈ heads := by
  simp [Std.HashSet.mem_insertMany_list]

/-!
For leastness, fix the rules and domain and enlarge only the fact set.
Every old relation tuple is still available, so at each premise the same
tuple can extend the same assignment. After each premise, every
assignment from the smaller fact set is still among those from the
larger fact set. After the join, binder completion and grounding make
the same choices available. The larger fact set therefore derives every
head the smaller one does.
-/

private theorem joinAtoms_mono {first second : FactSet} (included :
    FactSubset first second)
    (atoms : List Q1.Atom) : joinAtoms first atoms ⊆ joinAtoms second
      atoms := by
  unfold joinAtoms
  -- After each premise, the assignments from the first fold are in the
  -- second.
  apply List.foldl_rel (r := fun left right => left ⊆ right)
  · exact List.Subset.refl _
  · simp only [FactSubset, List.subset_def, List.mem_flatMap,
    List.mem_filterMap, mem_tuples] at *
    grind only

private theorem deriveHeads_mono {first second : FactSet} (included :
    FactSubset first second)
    (rules : List Rule) (domain : List String) :
    deriveHeads rules domain first ⊆ deriveHeads rules domain second :=
      by
  simp only [deriveHeads, List.subset_def, List.mem_flatMap,
    Rule.oneStepConsequences,
    List.mem_filterMap]
  rintro _ ⟨rule, inProgram, assignment, ⟨before, joined, completed⟩,
    grounded⟩
  have stillJoined := joinAtoms_mono included rule.premises joined
  exact ⟨rule, inProgram, assignment, ⟨before, stillJoined, completed⟩,
    grounded⟩

/-!
The termination measure includes the names and signatures of the current
facts so the bound applies to any input to the loop. A round adds only
facts already in this universe. Starting from the input facts, the
universe therefore stays the one determined by the program's signatures
and fixed domain.
-/

private def programRemainder (rules : List Rule) (domain : List String)
    (facts : FactSet) : Nat :=
  (programUniverse facts rules (domain ++ programDomain facts
    (rules.flatMap Rule.atoms)) \ facts).size

private theorem programRemainder_decreases (rules : List Rule) (domain :
    List String)
    (current : FactSet) (grows : ¬ (deriveHeads rules domain
      current).all current.contains = true) :
    programRemainder rules domain (current.insertMany (deriveHeads rules
      domain current)) <
      programRemainder rules domain current := by
  have supported := deriveHeads_supported rules current domain
  apply complement_decrease _ supported (Bool.eq_false_of_ne_true grows)
  -- The old facts and the derived heads use only signatures and names
  -- already in the universe.
  intro atom contained
  simp only [mem_programUniverse, programSignatures, List.mem_append,
    List.mem_map,
    Std.HashSet.mem_toList, mem_programDomain, mem_insertMany_iff,
      List.subset_def] at supported contained ⊢
  grind only [= Prod.mk.injEq]

/--
The least fact set containing the inputs and closed under the positive
rules.
-/
def materialize (facts : FactSet) (rules : List Rule) : FactSet :=
  let domain := programDomain facts (rules.flatMap Rule.atoms)
  let rec close (domain : List String) (current : FactSet) : FactSet :=
    let heads := deriveHeads rules domain current
    if heads.all current.contains then
      current
    else
      close domain (current.insertMany heads)
  termination_by programRemainder rules domain current
  decreasing_by
    exact programRemainder_decreases rules domain current
      (by assumption)
  close domain facts

/-!
The theorem follows the two branches of the loop. At a stable set,
every derived head is present, which gives closure immediately. In a
growing round, take any closed set containing the current facts.
Monotonicity and closure put all the new heads in it too. We can now
apply the induction hypothesis to the enlarged set. This proves that
the result contains the input, is closed, and lies inside every
closed extension of the input.
-/

/--
Materialization is the least closed fact set extending the input over
its program domain.
-/
theorem materialize_isLeastClosed (facts : FactSet) (rules : List Rule)
    :
    let domain := programDomain facts (rules.flatMap Rule.atoms)
    let result := materialize facts rules
    FactSubset facts result ∧ ClosedUnder rules domain result ∧
      ∀ other, FactSubset facts other → ClosedUnder rules domain other →
        FactSubset result other := by
  intro domain
  simp only [materialize]
  fun_induction materialize.close rules domain facts
  · rename_i current heads stable
    exact ⟨fun known => known,
      fun head derived => Std.HashSet.mem_iff_contains.mpr
        (List.all_eq_true.mp stable head derived),
      fun _ included _ => included⟩
  · rename_i current heads grows ih
    obtain ⟨keepsNext, isClosed, leastNext⟩ := ih
    refine ⟨fun known => keepsNext (mem_insertMany_iff.mpr (Or.inl
      known)), isClosed, ?_⟩
    intro other included closed
    exact leastNext other (fun {head} present =>
      (mem_insertMany_iff.mp present).elim included
        (fun derived => closed head (deriveHeads_mono included rules
          domain derived))) closed

end LogicDsl.D1
