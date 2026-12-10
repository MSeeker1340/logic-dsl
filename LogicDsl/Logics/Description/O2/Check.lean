import LogicDsl.Logics.Description.O1.Check
import LogicDsl.Logics.Description.O2.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O2

private structure RoleAssertion where
  role : String
  subject : String
  object : String

private def assignTypes (types : List O1.ElementType) (memberships :
    List (String × O1.Concept))
    (edges : List RoleAssertion) (names : List String)
    (assigned : List (String × O1.ElementType)) : Bool :=
  match names with
  | [] =>
    edges.all fun edge =>
      match assigned.lookup edge.subject, assigned.lookup edge.object
        with
      | some source, some target => source.allowsEdge edge.role target
      | _, _ => false
  | name :: rest =>
    let required := memberships.filterMap fun (individual, concept) =>
      if name == individual then some concept else none
    types.any fun element =>
      required.all element.holds && assignTypes types memberships edges
        rest
        ((name, element) :: assigned)

private def hasModel (sentences : List Sentence) (witness : Option
    O1.Concept) : Bool :=
  let axioms := sentences.filterMap fun
    | .inclusion inclusion => some inclusion
    | _ => none
  let memberships := sentences.filterMap fun
    | .instanceOf individual concept => some (individual, concept)
    | _ => none
  let edges : List RoleAssertion := sentences.filterMap fun
    | .related role subject object => some ⟨role, subject, object⟩
    | _ => none
  let names := ((memberships.map Prod.fst) ++
    edges.flatMap (fun edge => [edge.subject, edge.object])).eraseDups
  let types := O1.realizableTypes axioms (memberships.map Prod.snd ++
    witness.toList)
  types.any (fun element => witness.all element.holds) &&
    assignTypes types memberships edges names []

/-!
Named elements can take their required role successors from the
realizable types of anonymous elements. This lets a model omit every
unasserted edge between named elements.
-/

def entails (sentences : List Sentence) (claim : Sentence) : Bool :=
  match claim with
  | .inclusion inclusion => !(hasModel sentences (some
    inclusion.violation))
  | .instanceOf individual concept =>
    !(hasModel (.instanceOf individual (.neg concept) :: sentences)
      none)
  | .related role subject object =>
    (sentences.any fun
      | .related r s o => role == r && subject == s && object == o
      | _ => false) || !(hasModel sentences none)

end LogicDsl.O2
