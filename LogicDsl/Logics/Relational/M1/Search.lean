import LogicDsl.Logics.Relational.M1.Evaluation

set_option doc.verso true

/-!
Bounded model finding turns the search for an interpretation into a
finite question. Its *scope* is the maximum number of objects allowed in
the shared domain. For each permitted size we must consider which tuples
could belong to each primitive relation. Defined relations cost no
independent choices. Once the primitive tuples have been chosen,
evaluating their definitions determines the rest.

Fix the domain to Alice and one other object. How many binary employment
tuples can we make? For each of the two choices of employee there are
two choices of employer, giving four ordered pairs, including the two
self-pairs. In general, to enumerate tuples of one more position, put
each possible first object in front of each shorter tuple. At arity zero
the list of possibilities has one member, the empty tuple. Starting with
no possibilities at all would make it impossible to build even a unary
tuple by this recursion.
-/

namespace LogicDsl.M1

/--
All tuples of the given arity over this domain, including the empty
tuple at arity zero.
-/
def tuples (domain : List String) : Nat → R1.Tuples
  | 0 => [[]]
  | arity + 1 =>
    let tails := tuples domain arity
    domain.flatMap fun atom => tails.map (atom :: ·)

/-!
Having listed the possible tuples, we still have to choose a *set* of
them. For Works on the two-object domain, each of the four pairs may be
present or absent, giving sixteen possible employment relations. If we
also choose a unary Person relation, its two possible tuples introduce
two more independent yes-or-no decisions. Employed adds none. Its
projection must agree with whichever employment relation we chose.

The recursive search consumes one candidate tuple at a time. Both
branches keep the earlier choices. One branch omits this tuple, and if
that branch fails the other inserts it. At a leaf every primitive
membership question has an answer. R1 evaluates the declarations over
those answers, and the sentence evaluator tests all constraints with an
empty starting assignment. The first successful leaf suffices for a
request for one model. Failure requires exhausting both branches, which
explains the exponential cost even at a fixed size.
-/

private def search (declarations : Array R1.Declaration) (constraints :
    Array Formula)
    (domain : List String) (facts : F0.FactSet) : List F0.GroundAtom →
      Option Model
  | [] =>
    let model : Model := ⟨domain, R1.evaluate declarations facts⟩
    if constraints.all (Formula.eval model {}) then some model else none
  | tuple :: rest =>
    match search declarations constraints domain facts rest with
    | some model => some model
    | none => search declarations constraints domain (facts.insert
      tuple) rest

/-!
Which domains of a given size must we try? Distinct quoted names denote
distinct objects, including names used only in selections. We must keep
those objects fixed. For the other objects the language can observe
equality and membership but has no names of its own to distinguish them.
Rename these objects consistently in all tuples and assignments.
Equalities still compare the same way, including comparisons with a
fixed selection literal. Each membership witness moves with its tuple.
Since the renaming is one-to-one and covers the new domain, an absent
tuple stays absent, as difference requires. Projection and composition
carry witnesses along in the same way, and renaming a path renames its
endpoints. A quantifier over the renamed domain has a corresponding
choice for every object in the original. Thus one representative domain
per size suffices.

For every size from the number of required names up to the bound, we
include those names and fill the remaining slots with fresh ones. M1
uses the convention that domains are nonempty. Even a document
containing no literals starts at size one, so there is always an object
a quantifier can range over in a candidate. Skipping names already in
use ensures that a generated label cannot collide with a literal. For a
domain of size k, the search prepares k distinct labels starting at
{lit}`"$0"`. Each collision accounts for a slot already occupied by a
named object, leaving enough labels to fill the unoccupied slots. Trying
sizes in increasing order makes the first successful domain as small as
the requirements permit.
-/

/--
Search nonempty domains of size at most scope, starting with the
smallest.
-/
def findModel (declarations : Array R1.Declaration) (constraints : Array
    Formula)
    (scope : Nat) : Option Model := Id.run do
  let declarationNames := declarations.toList.flatMap fun declaration =>
    (declaration.body.map R1.Expr.constants).getD []
  let constraintNames := constraints.toList.flatMap Formula.constants
  let named := (declarationNames ++ constraintNames).eraseDups.mergeSort
  let smallest := max 1 named.length
  for size in [smallest : scope + 1] do
    let fresh := (List.range size).map fun index => s!"${index}"
    let unnamed := fresh.filter fun atom => !named.contains atom
    let domain := named ++ unnamed.take (size - named.length)
    let candidates := declarations.toList.flatMap fun declaration =>
      match declaration.body with
      | some _ => []
      | none =>
        let signature := declaration.signature
        (tuples domain signature.labels.length).map (fun tuple =>
          ⟨signature.name, tuple⟩)
    if let some model := search declarations constraints domain {}
      candidates then
      return some model
  return none

/-!
There are two distinct conclusions a request can justify. A returned
interpretation can be checked directly against the sentences. Exhaustion
establishes failure for the sizes tried. The very same sentences can
succeed when a later request admits one more object. The following
documents let us test both conclusions against the reasons we found by
hand.
-/

end LogicDsl.M1
