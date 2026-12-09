import LogicDsl.Logics.Description.O1.Elaboration
import LogicDsl.Logics.Description.O1.Semantics
import Lean.Elab.Command
import Lean.Elab.Tactic.Grind
import Lean.Elab.Deriving.ToExpr
import Lean.Util.CollectAxioms

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O1

open Lean Elab Command

deriving instance ToExpr for Concept
deriving instance ToExpr for Inclusion

private def checkProof (evidence : TSyntax `term) (goal : Expr) (levels : List Name) :
    TermElabM Unit :=
  Term.withLevelNames levels <| Term.withoutErrToSorry do
    let proof ← Term.elabTermEnsuringType evidence goal
    Term.synthesizeSyntheticMVarsNoPostponing
    let proof ← instantiateMVars proof
    if proof.hasSorry then
      throwErrorAt evidence "ontology evidence depends on sorry"
    let name ← mkFreshUserName `LogicDsl.ontologyCheck
    withOptions (Elab.async.set · false) do
      addDecl (.thmDecl { name, levelParams := levels, type := goal, value := proof })
    if (← collectAxioms name).contains ``sorryAx then
      throwErrorAt evidence "ontology evidence depends on sorry"

/-- Report a consequence only after Lean checks a proof. Failed automatic proof
search leaves the claim inconclusive. Explicit evidence must typecheck. -/
def elabCheck (source : Syntax) (evidence : Option (TSyntax `o1Evidence))
    (entailment countermodel : Expr) (automatic : TSyntax `term) : CommandElabM Unit :=
  withoutModifyingEnv <| runTermElabM fun _ => do
    match evidence with
    | none =>
      if (← observing? (checkProof automatic entailment [`u])).isSome then
        logInfoAt source "Entailed."
      else
        logInfoAt source "Inconclusive. Supply a proof or a countermodel."
    | some evidence =>
      match evidence with
      | `(o1Evidence| using $proof:term) =>
        checkProof proof entailment [`u]
        logInfoAt source "Entailed."
      | `(o1Evidence| with countermodel $proof:term) =>
        checkProof proof countermodel []
        logInfoAt source "Not entailed. Countermodel verified."
      | _ => throwErrorAt evidence "expected a proof or a countermodel"

/-- Check an inclusion against the axioms visible at the request. -/
def elabInclusionCheck (source : Syntax) (evidence : Option (TSyntax `o1Evidence))
    (axioms : List Inclusion) (claim : Inclusion) : CommandElabM Unit := do
  let premises := toExpr axioms
  let conclusion := toExpr claim
  let entailment := mkApp2 (mkConst ``Entails [.param `u]) premises conclusion
  let countermodel := mkApp2 (mkConst ``HasCountermodel [.zero]) premises conclusion
  let automatic ← `(term| by
    simp only [Entails, Satisfies, Inclusion.Holds, Concept.Holds,
      List.forall_mem_cons, List.not_mem_nil, imp_true_iff]
    grind)
  elabCheck source evidence entailment countermodel automatic

end LogicDsl.O1
