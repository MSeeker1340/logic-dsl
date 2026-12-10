import LogicDsl.Logics.Description.O1.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O1

/-!
At a single domain element, the named concepts and role restrictions
determine every Boolean combination. We enumerate their truth
assignments and discard ones that cannot occur together in a model.
-/

private def Concept.atoms : Concept → List Concept
  | .top | .bottom => []
  | .named name => [.named name]
  | .neg body => body.atoms
  | .conj left right | .disj left right => left.atoms ++ right.atoms
  | .some role filler => .some role filler :: filler.atoms
  | .all role filler => .all role filler :: filler.atoms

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
claim. Each round that continues removes at least one type, so the
number of candidates bounds the number of rounds. -/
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

def Inclusion.violation (claim : Inclusion) : Concept :=
  .conj claim.sub (.neg claim.sup)

/-- An inclusion fails exactly when some realizable type has its left
concept and lacks its right concept. -/
def entails (axioms : List Inclusion) (claim : Inclusion) : Bool :=
  let violation := claim.violation
  !(realizableTypes axioms [violation]).any (fun element =>
    element.holds violation)

end LogicDsl.O1
