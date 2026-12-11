import LogicDsl.Logics.Relational.M1.Evaluation

set_option doc.verso true

/-!
Bounded model finding asks whether the sentences hold together on a
finite domain. M1 takes a domain to have at least one object. The scope
of a search is the largest number of objects it may try. On a fixed
finite domain we can enumerate the possible tuples for each primitive
relation. For a binary relation over two objects there are four
possible ordered pairs, since each position can take either object. At
arity zero there is one possible tuple, the empty tuple. Deciding
whether it belongs still gives two interpretations.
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
At each possible primitive tuple, first try leaving it out. If that
branch finds no model, try putting the tuple in. A leaf supplies a
complete interpretation for the primitive relations. R1 then computes
the defined relations. A leaf succeeds when every sentence holds under
the empty starting assignment. With one independent choice per possible
primitive tuple, the number of leaves can grow exponentially.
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
It remains to choose the domains to try. Distinct quoted names denote
distinct objects, including names used in selection tests. We start
with all these objects and use fresh names for any others. Why try only
one domain of each size? Renaming the remaining objects consistently
preserves equality, tuple membership, and each algebra operation. The
same renaming carries witnesses for quantifiers to witnesses in the new
domain. Thus every satisfying interpretation at that size has a
counterpart on our chosen domain.

Trying sizes in increasing order returns a model of the smallest size
allowed by the constraints, if one exists within the bound. Exhausting
the choices rules out models only within that bound.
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

end LogicDsl.M1
