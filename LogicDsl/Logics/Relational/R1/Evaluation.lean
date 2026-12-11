import LogicDsl.Logics.Relational.F0.Facts
import LogicDsl.Logics.Relational.R1.AbstractSyntax

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
An interpretation gives a set of tuples to each relation name. It turns
the construction described by an expression into a particular result. To
calculate that result we can interpret the leaves, then combine their
tuples according to each enclosing operation. We enumerate a finite
relation with a list and use tuple membership to give that list its
mathematical meaning.

Work through the first employment calculation. The two employment tuples
are Alice at the lab and Alice at the clinic. Initially the only
location tuple is the lab in New Zealand. Product yields two
four-position tuples. Reading positions 1 and 2 gives lab and lab in the
first, clinic and lab in the second. Their equality selects only the
first. Reading positions 0 and 3 from that survivor yields Alice and New
Zealand. Notice when the clinic disappears. It participates in the
product, then fails the test.
-/

namespace LogicDsl.R1

abbrev Tuples := List (List String)
abbrev Instance := Std.HashMap String Tuples

/--
The Cartesian product concatenates every left tuple with every right
tuple.
-/
def product (left right : Tuples) : Tuples :=
  (left.flatMap fun lhs => right.map (lhs ++ ·)).eraseDups

/-!
A test needs the value of each comparison operand for the current tuple.
A literal gives the same value for every tuple, whereas an index asks
for a component of this one. Lean's list lookup returns an option. In
checked documents the arity check on a fact and the label check on an
expression together ensure that an indexed position exists.
-/

def SelectionOperand.value (tuple : List String) : SelectionOperand →
    Option String
  | .position index => tuple[index]?
  | .literal value => some value

/--
Selection compares two values from the tuple or the written literals.
-/
def SelectionOperand.matches (left right : SelectionOperand) (tuple :
    List String) : Bool :=
  match left.value tuple, right.value tuple with
  | some lhs, some rhs => lhs == rhs
  | _, _ => false

/-!
For composition we can do the matching as we visit the inputs. Given
Alice at the clinic, inspect the head of each location tuple. A lab
tuple contributes nothing. A clinic tuple contributes its remaining
country after we remove the clinic from the employment tuple as well. If
we now locate the clinic in New Zealand, this match and the lab match
yield identical output. Removing duplicates is essential here. Otherwise
the number of ways to recover a workplace would change the result of an
operation that was supposed to forget it.
-/

/--
Compose two relations by matching the last value of a left tuple with
the first value of a right tuple.
-/
def compose (left right : Tuples) : Tuples :=
  let tuples := left.flatMap fun lhs =>
    right.filterMap fun
      | first :: suffix =>
        if lhs.getLast? == some first then some (lhs.dropLast ++ suffix)
          else none
      | [] => none
  tuples.eraseDups

/-!
# Paths of positive length

One composition of an edge relation with itself answers a question about
exactly two steps. No expression that merely repeats that composition a
fixed number of times can follow chains of every length. Positive
transitive closure adds an operation whose result includes the endpoints
of paths of *any* positive length. A finite graph can have infinitely
many walks around a cycle, but it has only finitely many endpoint pairs.

We can compute those pairs by allowing intermediate vertices one at a
time. Initially we have just the edges. Suppose the lab leads to the
museum, the museum to the park, and the park to the station. If we
process the museum first, we add lab–park. When we process the park,
that new pair can meet park–station, giving lab–station. Try reversing
the order. Processing the park first makes museum–station available. The
museum then connects the lab to that longer path.

At a vertex, take the pairs arriving there and the pairs leaving there,
compose them, and keep the old pairs as well. After the step we can use
this vertex along with all previously allowed interior vertices. Every
intermediate vertex occurs in some edge, so the flattened list of edge
endpoints supplies all the vertices the fold needs. Starting from edges
gives positive paths. A vertex will reach itself precisely when a
nonempty route comes back to it.
-/

/--
Add the pairs obtained by composing paths through the given vertex.
-/
def extendThrough (paths : Tuples) (vertex : String) : Tuples :=
  let incoming := paths.filter fun tuple => tuple.getLast? == some
    vertex
  let outgoing := paths.filter fun tuple => tuple.head? == some vertex
  (paths ++ compose incoming outgoing).eraseDups

/-- Positive transitive closure of a binary relation. -/
def transitiveClosure (edges : Tuples) : Tuples :=
  let vertices := edges.flatten.eraseDups
  vertices.foldl (init := edges.eraseDups) extendThrough

/-!
With these operations defined, interpreting a tree needs only the
results of its immediate operands. Projection deserves a closer look.
Mapping the chosen indices over each tuple preserves their requested
order, and removing duplicates afterward accounts for any information
lost. What happens with no indices? Every input tuple maps to the empty
tuple. On a nonempty input we get the singleton relation containing that
tuple. On an empty input we get the empty relation. Even a result with
zero positions can distinguish whether a witness existed.
-/

/-- Evaluate an expression using the relations available so far. -/
def Expr.eval (relations : Instance) : Expr → Tuples
  | .relation name => relations[name]?.getD []
  | .select left right input => (input.eval relations).filter
    (left.matches right)
  | .project positions input =>
    let tuples := input.eval relations
    (tuples.map fun tuple => positions.filterMap (tuple[·]?)).eraseDups
  | .product left right => R1.product (left.eval relations) (right.eval
    relations)
  | .compose left right => R1.compose (left.eval relations) (right.eval
    relations)
  | .union left right => (left.eval relations ++ right.eval
    relations).eraseDups
  | .difference left right =>
    let excluded := right.eval relations
    (left.eval relations).filter fun tuple => !excluded.contains tuple
  | .closure input => transitiveClosure (input.eval relations)

/-!
A single expression takes an interpretation as an input. A sequence of
declarations builds that interpretation. At a primitive declaration we
fetch its currently asserted tuples from F0. At a definition we evaluate
its body using the map accumulated so far. Since checking admitted only
earlier references, each leaf can already find the result it needs.
Inserting the computed result makes the declaration available to the
next one.
-/

/--
Compute all declared relations in source order, using facts for
primitive relations.
-/
def evaluate (declarations : Array Declaration) (facts : F0.FactSet) :
    Instance :=
  declarations.foldl (init := {}) fun relations declaration =>
    let name := declaration.signature.name
    let tuples := match declaration.body with
      | none => facts.tuples name
      | some body => body.eval relations
    relations.insert name tuples

end LogicDsl.R1
