import LogicDsl.Logics.Relational.M1.Evaluation

set_option doc.verso true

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
complete interpretation for the primitive relations.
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
