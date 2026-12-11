import LogicDsl.Logics.Relational.R1.Elaboration
import LogicDsl.Logics.Relational.R1.Evaluation
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A named definition lets us reuse a construction as the supplied facts
change. A fact contributes a tuple to a primitive relation. A query
evaluates the definitions against all the facts above that request, so
two requests for the same name can give different answers.

The document reader keeps the declarations and the facts separately. At
a query it uses the requested signature to label the resulting tuples.
The formatting helper is in the Utilities appendix. When several DSLs
are imported, `dsl r1 { … }` selects this one explicitly.
-/

namespace LogicDsl.R1

open Lean Elab Command

declare_syntax_cat r1Item
syntax r1Decl : r1Item
syntax f0Atom : r1Item
syntax "#query" ident : r1Item

syntax (priority := 690) "dsl" "{" (r1Item ";")* "}" : command
syntax "dsl" &"r1" "{" (r1Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `r1Item)) : CoreM Unit
    := do
  let mut context : Context := {}
  let mut facts : F0.FactSet := {}
  for item in items do
    match item with
    | `(r1Item| $source:r1Decl) =>
      context ← elabDeclaration context source
    | `(r1Item| $source:f0Atom) =>
      let atom ← F0.elabAtom context.signatures source
      if context.declarations.any (fun decl => decl.signature.name ==
        atom.relation && decl.body.isSome) then
        throwErrorAt source
          "cannot assert a tuple for defined relation '{atom.relation}'"
      facts := facts.insert atom
    | `(r1Item| #query $name:ident) =>
      let signature ← F0.lookupRelation context.signatures name
      let relations := evaluate context.declarations facts
      logInfoAt item (Utilities.formatAssignments signature.labels
        (relations[signature.name]?.getD []))
    | _ => throwErrorAt item "unrecognized R1 item"

elab_rules : command
  | `(dsl { $[$items:r1Item;]* }) => liftCoreM (elabDocument items)
  | `(dsl r1 { $[$items:r1Item;]* }) => liftCoreM (elabDocument items)

/-!
To recover the country for an employment fact, pair each employment
tuple with every location tuple. Call the organization from the
location tuple `site` so we can distinguish it from `org` in the
employment tuple. Selection keeps the pairs where those two values
agree. Projection keeps the person and country. Composition
`Works · Located` does these three steps together in this case.
-/

/-!
At the first request Alice has two workplaces but only the lab has a
country. Which tuples will the next request gain once we locate the
clinic and add Bob? Compare that answer with the request using
composition.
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
  #query InCountry;
  Located("clinic", "nz");
  Works("bob", "clinic");
  #query InCountry;
  #query InCountryByComposition;
  #query LabWork;
  #query Employed;
}

/-!
Only the lab supplies a match for Alice at the first request. At the
second, the clinic supplies another match for Alice and a first one for
Bob. Projecting leaves one pair for Alice and one for Bob. The two
definitions of the person–country relation agree here. The last two
requests show what selection and projection each keep from employment
alone.
-/

/-!
# Positive transitive closure

To find pairs of places connected only indirectly, first combine the
trails and shuttles. Composing these connections with themselves gives
paths of exactly two steps. Closure allows any positive number of
steps. Subtract the direct connections from the closure, then keep only
the destination of each remaining pair. A destination thus qualifies if
at least one source can reach it and has no direct connection to it.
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
  #query Indirect;
  #query IndirectDestination;
}

/-!
The museum is two steps from the lab via the library. The direct
shuttle from the lab to the museum excludes that pair from `Indirect`.
The shortest path from the lab to the station takes three steps via the
museum and the park. That pair belongs to `Indirect`. Both the lab and
the library yield the park as an indirect destination, so the
projection counts it once.
-/

end LogicDsl.R1
