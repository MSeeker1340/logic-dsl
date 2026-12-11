import LogicDsl.Logics.Description.O1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O1

/-!
An *element type* records the truth values of the relevant
concepts at one element. We need these types because a
counterexample to an inclusion is a single element. Its
truth values can tell us whether it falsifies the inclusion.
We still have to determine whether those values can occur in
a model of the axioms. We will start with a finite list of
assignments and remove ones that cannot be realized. The check
needs no supplied domain size.

It is enough to choose values for primitive concepts and whole
role restrictions, which the checker calls *atoms*. The constants
and Boolean connectives then determine all the other values.
We also collect atoms inside fillers because we will have to
evaluate those fillers at targets. The axioms and the claim
give us a finite list even for an infinite model.
-/

private def Concept.atoms : Concept → List Concept
  | .top | .bottom => []
  | .named name => [.named name]
  | .neg body => body.atoms
  | .conj left right | .disj left right => left.atoms ++ right.atoms
  | .some role filler => .some role filler :: filler.atoms
  | .all role filler => .all role filler :: filler.atoms

/-!
An assignment chooses a Boolean for each collected atom.
{lit}`ElementType.holds` looks up atoms and computes the constants
and connectives. The checker collects every atom it will test,
so the default lookup value is unused for these expressions.
-/

/--
The truth values of the named concepts and restrictions at an element.
-/
abbrev ElementType := List (Concept × Bool)

def ElementType.holds (element : ElementType) : Concept → Bool
  | .top => true
  | .bottom => false
  | .neg body => !(element.holds body)
  | .conj left right => element.holds left && element.holds right
  | .disj left right => element.holds left || element.holds right
  | atom => (element.lookup atom).getD false

private def assignments : List Concept → List ElementType
  | [] => [[]]
  | atom :: rest =>
    (assignments rest).flatMap fun values =>
      [(atom, false) :: values, (atom, true) :: values]

/-!
Some combinations of truth values rule out edges. If
{lit}`∀ Works.Organization` is true at the source, every allowed
{lit}`Works` target must belong to {lit}`Organization`. If
{lit}`∃ Works.Organization` is false, every allowed {lit}`Works` target
must fail {lit}`Organization`. These two tests limit the edges a
model may have. A true existential and a false universal each
require an edge, to a target that respectively satisfies or
fails the corresponding filler.

For instance, try assigning true to {lit}`∃ Works.Organization`
and false to {lit}`∃ Works.⊤`. The first choice calls for a workplace
witness. The second forbids every {lit}`Works` edge since every
target satisfies {lit}`⊤`. Such a type has no allowed witness.
-/

/-- Every edge must respect the source's true universal restrictions and
false existential restrictions on that role. -/
def ElementType.allowsEdge (source : ElementType) (role : String)
    (target : ElementType) : Bool :=
  source.all fun
    | (.all restricted filler, true) => restricted != role ||
      target.holds filler
    | (.some restricted filler, false) => restricted != role ||
      !(target.holds filler)
    | _ => true

private def ElementType.hasWitnesses (source : ElementType) (available :
    List ElementType) : Bool :=
  source.all fun
    | (.some role filler, true) =>
      available.any fun target => source.allowsEdge role target &&
        target.holds filler
    | (.all role filler, false) =>
      available.any fun target => source.allowsEdge role target &&
        !(target.holds filler)
    | _ => true

/-!
*Type elimination* starts with every assignment that obeys the
inclusions at its element. For example, a {lit}`LabStaff` member must
satisfy the restriction that {lit}`Employed` abbreviates. A round
removes types whose obligations have no allowed witnesses among
the current candidates. Losing a candidate can remove another type's
last witness, so we repeat. Each changing round deletes at least
one type. The initial number of types therefore bounds the
number of rounds. If every round changes the list, the search
ends with no candidates.
-/

private def eliminate (remainingRounds : Nat) (types : List ElementType)
    : List ElementType :=
  match remainingRounds with
  | 0 => types
  | rounds + 1 =>
    let supported := types.filter (fun source => source.hasWitnesses
      types)
    if supported.length == types.length then types else eliminate rounds
      supported

/-- Compute the types realizable in models of the inclusions. The
additional concepts supply subexpressions from the assertions and the
claim without imposing more axioms. Each round that continues
removes at least one type, so the number of candidates bounds
the number of rounds. -/
def realizableTypes (axioms : List Inclusion) (concepts : List Concept)
    : List ElementType :=
  let roots := axioms.flatMap (fun inclusion => [inclusion.sub,
    inclusion.sup]) ++ concepts
  let atoms := (roots.flatMap Concept.atoms).eraseDups
  let candidates := (assignments atoms).filter fun element =>
    axioms.all fun inclusion => !(element.holds inclusion.sub) ||
      element.holds inclusion.sup
  -- Each round that continues removes at least one type.
  eliminate candidates.length candidates

/-!
Every type occurring in a model survives. It passes the
inclusion tests, and the types of its actual witnesses survive
alongside it at every round. Conversely, a nonempty final set
gives a model. Use one element per surviving type, interpret
primitive membership by its recorded value, and include every
allowed role edge. Each surviving type has every required witness
among the survivors. To see that a collected expression holds
at a model element exactly when its type says so, induct on the
expression. In a restriction, the induction hypothesis identifies
the filler's value at each target. The allowed edges and available
witnesses then give the required value of the restriction.

Thus to falsify an inclusion we need a surviving type that
satisfies its left side and the negation of its right side.
If nothing survives, the axioms have no model and entail every
inclusion. Lean checks the terminating definitions and the
worked countermodel in the semantics section. The model
argument here explains why the Boolean check decides entailment.
-/

def Inclusion.violation (claim : Inclusion) : Concept :=
  .conj claim.sub (.neg claim.sup)

/-- An inclusion fails exactly when some realizable type has its left
concept and lacks its right concept. -/
def entails (axioms : List Inclusion) (claim : Inclusion) : Bool :=
  let violation := claim.violation
  !(realizableTypes axioms [violation]).any (fun element =>
    element.holds violation)

end LogicDsl.O1
