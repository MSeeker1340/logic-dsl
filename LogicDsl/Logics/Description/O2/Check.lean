import LogicDsl.Logics.Description.O1.Check
import LogicDsl.Logics.Description.O2.AbstractSyntax

set_option doc.verso true

namespace LogicDsl.O2

/-!
An *assignment of types to names* describes what must hold of
the individuals in a candidate model. The O1 checker gives us
the types realizable under the inclusions. Each concept
assertion restricts the choice of type for its name, and each
role assertion requires an allowed edge between the chosen
types. An actual model provides such choices by reading off
the type at each denotation.

The search chooses a type for each name in an assertion, testing its
required memberships as it goes. Once both endpoints of every
asserted edge have a type, it can test all the edges. If a
choice fails, the next candidate type is tried.
-/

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

/-!
Conversely, a successful assignment can be realized in a model.
Start with the O1 construction using one anonymous element for
each surviving type. Add one named copy of its assigned type
for each name, giving the copy the primitive memberships of its
type. From each copy, add all allowed edges to the
anonymous elements so its restrictions have their witnesses.
Add the asserted edges between the named copies. These edges
are allowed, so they preserve each source's restrictions.
Names mentioned only in declarations can denote any element
of the nonempty domain.

The model just constructed uses a separate copy for each name
to show that such a model exists. The interpretation rules
still allow names to co-denote. The construction works because
O2 has no individual equality or restrictions on the number
of successors.

When looking for a violation of an inclusion, we ask for a
surviving type with one extra property: it must satisfy the
violation concept. Any element, named or anonymous, can witness
that violation. Without this extra requirement, the search
still needs at least one surviving type because the domain
must be nonempty.
-/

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
Each possible claim tells us what to look for in a countermodel.
An inclusion can fail at any element. An assertion of concept
membership can fail only at the denotation of its name, so
the checker adds the negated concept as a requirement on that
name. For a positive role assertion, the construction above
includes only the asserted edges between named copies. Thus
a role edge follows if it is asserted or if the ontology has
no model. Otherwise that construction omits the requested
edge and gives a countermodel.

The searches are finite because the type list and the list of
names are finite. The number of types can grow exponentially
with the number of atoms collected by O1, and this second
search may try many assignments of those types to names.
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
