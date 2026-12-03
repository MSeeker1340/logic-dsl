import LogicDsl.Logics.Relational.R1.Elaboration
import LogicDsl.Logics.Relational.R1.Evaluation
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A fact supplies a tuple for a primitive relation. A query evaluates the
definitions using all tuples supplied so far. When several DSLs are imported,
`dsl r1 { … }` selects this language explicitly.
-/

namespace LogicDsl.R1

open Lean Elab Command

declare_syntax_cat r1Item
syntax r1Decl : r1Item
syntax f0Atom : r1Item
syntax "#query" ident : r1Item

syntax (priority := 690) "dsl" "{" (r1Item ";")* "}" : command
syntax "dsl" &"r1" "{" (r1Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `r1Item)) : CoreM Unit := do
  let mut context : Context := {}
  let mut facts : F0.FactSet := {}
  for item in items do
    match item with
    | `(r1Item| $source:r1Decl) =>
      context ← elabDeclaration context source
    | `(r1Item| $source:f0Atom) =>
      let atom ← F0.elabAtom context.signatures source
      if context.declarations.any (fun decl => decl.signature.name == atom.relation && decl.body.isSome) then
        throwErrorAt source "cannot assert a tuple for defined relation '{atom.relation}'"
      facts := facts.insert atom
    | `(r1Item| #query $name:ident) =>
      let signature ← F0.lookupRelation context.signatures name
      let relations := evaluate context.declarations facts
      logInfoAt item (Utilities.formatAssignments signature.labels (relations[signature.name]?.getD []))
    | _ => throwErrorAt item "unrecognized R1 item"

elab_rules : command
  | `(dsl { $[$items:r1Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl r1 { $[$items:r1Item;]* }) => liftCoreM (elabDocument items)

/-!
To recover the country for an employment fact, pair each employment tuple
with every location tuple. Call the organization from the location tuple
`site` so we can distinguish it from `org` in the employment tuple.
Selection keeps the pairs where those two values agree. Projection keeps
the person and country. Composition `Works · Located` does these three
steps together in this case.
-/

dsl {
  def Works(person, org);
  def Located(org, country);
  def Employed(person) := π(person) Works;
  def Location(site, country) := Located;
  def Candidates(person, org, site, country) := Works × Location;
  def Matching(person, org, site, country) := σ(org = site) Candidates;
  def InCountry(person, country) := π(person, country) Matching;
  def InCountryByComposition(person, country) := Works · Located;
  def LabWork(person, org) := σ(org = "lab") Works;
  Works("alice", "lab");
  Works("alice", "clinic");
  Located("lab", "nz");
  #query InCountry; -- [{person: "alice", country: "nz"}]
  Located("clinic", "nz");
  Works("bob", "clinic");
  #query InCountry; -- [{person: "alice", country: "nz"}, {person: "bob", country: "nz"}]
  #query InCountryByComposition; -- [{person: "alice", country: "nz"}, {person: "bob", country: "nz"}]
  #query LabWork; -- [{person: "alice", org: "lab"}]
  #query Employed; -- [{person: "alice"}, {person: "bob"}]
}

/-!
# Positive transitive closure

Which places can we reach without a direct connection? First combine the
trails and shuttles. Composing these connections with themselves gives
paths of exactly two steps. Closure allows any positive number of steps.
Subtract the direct connections from the closure, then keep only the
destination of each remaining pair.
-/

dsl {
  def Trail(src, dst);
  def Shuttle(src, dst);
  Trail("lab", "library");
  Trail("library", "museum");
  Trail("museum", "park");
  Shuttle("park", "station");
  Shuttle("lab", "museum");
  def Direct(src, dst) := Trail ∪ Shuttle;
  def TwoSteps(src, dst) := Direct · Direct;
  def Reach(src, dst) := Direct⁺;
  def Indirect(src, dst) := Reach ∖ Direct;
  def IndirectDestination(dst) := π(dst) Indirect;
  #query TwoSteps;
  -- [{src: "lab", dst: "museum"}, {src: "lab", dst: "park"},
  --  {src: "library", dst: "park"}, {src: "museum", dst: "station"}]
  #query Indirect;
  -- [{src: "lab", dst: "park"}, {src: "lab", dst: "station"},
  --  {src: "library", dst: "park"}, {src: "library", dst: "station"},
  --  {src: "museum", dst: "station"}]
  #query IndirectDestination; -- [{dst: "park"}, {dst: "station"}]
}

/-!
The museum is two steps from the lab via the library. The direct shuttle
from the lab to the museum excludes that pair from `Indirect`. The shortest
path from the lab to the station takes three steps via the museum and the
park. That pair belongs to `Indirect`. Both the lab and the library yield
the park as an indirect destination, so the projection counts it once.
-/

end LogicDsl.R1
