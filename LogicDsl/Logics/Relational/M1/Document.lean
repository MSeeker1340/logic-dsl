import LogicDsl.Logics.Relational.M1.Elaboration
import LogicDsl.Logics.Relational.M1.Search
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A model request gives an observable meaning to a sequence of
declarations and sentences. It asks for one domain and one
interpretation that satisfy *all* the requirements above the request
together. This changes what a familiar line of syntax does. In R1,
recording an employment fact supplied one member of an input relation.
Here a ground atom is itself a sentence. It requires the search to
include a particular tuple, leaving it free to include other tuples when
the remaining sentences allow them.

A ground assertion can even refer to a defined relation. Requiring Alice
in Employed constrains Works through the projection. The search cannot
meet the requirement simply by inserting Alice into Employed, since it
has to display the projection of its actual employment choices. Seeing
both relations is what makes a returned model possible to inspect.
-/

namespace LogicDsl.M1

open Lean Elab Command

declare_syntax_cat m1Item
syntax r1Decl : m1Item
syntax m1Formula : m1Item
syntax "#query" &"model" " for " num : m1Item

syntax (priority := 680) "dsl" "{" (m1Item ";")* "}" : command
syntax "dsl" &"m1" "{" (m1Item ";")* "}" : command

/-!
We display the domain first so that even an object that occurs in no
tuple is visible. Then, in declaration order, we pair the output labels
of each signature with the tuples calculated for it. A request only
observes the accumulated declarations and sentences. A later request can
use the same requirements with a different bound. When other fragments
are imported, `dsl m1` selects this language explicitly.
-/

private def renderModel (declarations : Array R1.Declaration) (model :
    Model) : String :=
  let domain := "[" ++ String.intercalate ", " (model.domain.map
    reprStr) ++ "]"
  let relations := declarations.toList.map fun declaration =>
    let signature := declaration.signature
    let tuples := model.relations[signature.name]?.getD []
    signature.name ++ " = " ++ Utilities.formatAssignments
      signature.labels tuples
  String.intercalate "\n" (("Domain = " ++ domain) :: relations)

private def elabDocument (items : Array (TSyntax `m1Item)) : CoreM Unit
    := do
  let mut context : R1.Context := {}
  let mut constraints : Array Formula := #[]
  for item in items do
    match item with
    | `(m1Item| $source:r1Decl) =>
      context ← R1.elabDeclaration context source
    | `(m1Item| $source:m1Formula) =>
      constraints := constraints.push (← elabFormula
        ⟨context.signatures, []⟩ source)
    | `(m1Item| #query model for $bound:num) =>
      let scope := bound.getNat
      match findModel context.declarations constraints scope with
      | some model => logInfoAt item (renderModel context.declarations
        model)
      | none => logInfoAt item s!"No model within scope {scope}."
    | _ => throwErrorAt item "unrecognized M1 item"

elab_rules : command
  | `(dsl { $[$items:m1Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl m1 { $[$items:m1Item;]* }) => liftCoreM (elabDocument items)

/-!
# Reading an employment model

Before reading the first output, try to complete the model with one
object. Alice must be a person. Since every person is employed, a tuple
of Works must have Alice in its first position. Since self-employment is
forbidden, its second position must hold a different object. Which of
these obligations fails if we leave Works empty? Which fails if we
include the sole possible pair? Now raise the bound to three. Predict
how many objects will appear, remembering the order in which the search
tries sizes.
-/

dsl {
  def Person(person);
  def Works(person, org);
  def Employed(person) := π(person) Works;
  Person("alice");
  ∀ p, Person(p) → p ∈ Employed;
  ∀ p, ¬ Works(p, p);
  #query model for 1;
  #query model for 3;
}

/-!
The first output reports exhaustion at one. At the larger bound the
search stops at two objects. Read the two entries in the employment
tuple separately. Alice discharges the requirement on the first
position, and the fresh object supplies a distinct value for the second.
Projecting that tuple accounts for the displayed Employed relation. The
extra object need not occur in Person. The implication imposes
employment only on those objects the model puts in Person.

# A required path with a forbidden edge

A requirement on positive closure leaves the length and intermediate
vertices of its witness open. Here we require start to reach end, then
forbid the direct edge between them. Can loops at either named vertex
make those two requirements compatible on a two-object domain? In any
proposed path consider its *first departure* from start. On that domain
the only place it can go upon departure is end. However many loops
precede it, that step would be the forbidden edge. Predict how the
situation changes when the domain may contain a third object.
-/

dsl {
  def Edge(src, dst);
  ("start", "end") ∈ Edge⁺;
  ¬ Edge("start", "end");
  #query model for 2;
  #query model for 3;
}

/-!
Read the final model from start. The edge from start goes to the fresh
object, whose edge goes on to end. Composing these edges witnesses
membership of the endpoint pair in the positive closure. Looking up the
same pair in the primitive edge relation finds no direct edge. This one
interpretation therefore satisfies both sentences.

We began with the freedom to name and combine constructions on
relations. The path example uses that freedom twice. An algebraic
expression states exactly which pairs count as reachable for any given
edges. A sentence then constrains one of those pairs while leaving the
edges open. Once the search supplies edges, we can check its answer
using the very same meaning of the expression that we established in R1.
-/

end LogicDsl.M1
