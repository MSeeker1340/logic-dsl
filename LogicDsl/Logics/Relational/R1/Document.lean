import LogicDsl.Logics.Relational.R1.Elaboration
import LogicDsl.Logics.Relational.R1.Evaluation
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A query on a named relation observes the value of its defining
expression at a particular point in a document. This distinction matters
as soon as a modeler adds facts below a definition. Freezing the result
when we read the definition would make later employment facts invisible.
We keep the construction itself, so that a request can use every fact
supplied above it.

Three forms of item suffice. A declaration adds a signature and perhaps
a definition. A ground atom contributes one tuple to a primitive
relation. A query asks for the current tuples of a declared name. The
explicit spelling `dsl r1` selects this document language when several
fragments are imported. The examples below use the shorter `dsl` form.
Its parser priority helps Lean choose among the document grammars that
accept that spelling.
-/

namespace LogicDsl.R1

open Lean Elab Command

declare_syntax_cat r1Item
syntax r1Decl : r1Item
syntax f0Atom : r1Item
syntax "#query" ident : r1Item

syntax (priority := 690) "dsl" "{" (r1Item ";")* "}" : command
syntax "dsl" &"r1" "{" (r1Item ";")* "}" : command

/-!
A declaration and a fact update different parts of the state. In
particular, adding a fact directly to a defined relation could make its
membership disagree with the very expression that defines it. The fact
branch checks for this case before insertion. In the query branch, the
requested name gives us the output labels and evaluation gives us the
tuples. The formatting helper in the Utilities appendix puts each value
beside its label and displays the answers in sorted order.
-/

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
# Computing the country of employment

Follow the first request down the chain of definitions. `Location` gives
the location positions fresh labels. `Candidates` pairs tuples,
`Matching` removes disagreements between the two workplace positions,
and `InCountry` retains person and country. `InCountryByComposition`
describes the same match directly. Each definition can be queried in its
own right.

At the first request, which of Alice's workplaces can witness a country?
Before the second request, the clinic gains a location and Bob starts
working there. Work out which new *matches* these facts create, then
which new *pairs* the projection will display. Use that count to predict
the second output. Would doing the matching in a single composition
change the third output?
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
The first request has one witness, the lab. At the second there are
three matches. Alice goes through the lab and through the clinic. Bob
goes through the clinic. Projection keeps two person–country pairs. The
direct composition gives those same two pairs. The last requests return
to employment alone. Selection for the lab retains both positions of
Alice's lab tuple. Projecting onto person retains Alice and Bob once
each, regardless of their workplaces.

# Removing direct connections

Difference lets us ask a more precise question about reachability. We
want pairs for which some route exists *and* no direct connection
exists. First take the union of the trails and shuttles so that a route
can use either kind of edge at each step. Two copies of this union in a
composition give routes of exactly two steps. Positive closure includes
these and routes of every other positive length.

Compare two pairs before running the queries. We can go from the lab to
the museum via the library, but there is also a direct shuttle. We can
go from the lab to the station via the museum and the park. Which of
these pairs will appear in `TwoSteps`? Which will survive subtracting
`Direct` from `Reach`?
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
The lab–museum pair is in the first output because of the two trails. It
drops out of the second because of the shuttle. The lab–station pair
first appears in the second output. Its shortest route takes three
steps, and there is no direct connection to remove. Difference tests
whole pairs. A direct connection excludes a pair even when that pair
also has a longer route. The last projection keeps the park and the
station because each is an indirect destination from at least one
source.

A calculation establishes what happened on these facts. To justify
rearranging expressions, or to know that the closure operation
implements positive paths for every binary input, we need an argument
about arbitrary members of an arbitrary result.
-/

end LogicDsl.R1
