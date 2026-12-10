import LogicDsl.Logics.Relational.D2.Elaboration
import LogicDsl.Logics.Relational.D2.Evaluation
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A rule enters the document's context only after the resulting program
passes the dependency check. Each request uses the current facts and
rules, so a later assertion can change the result of a negated premise.
Closed checks and named formulas use the tuples in the stratified
closure.
-/

namespace LogicDsl.D2

open Lean Elab Command

declare_syntax_cat d2Item
syntax f0Decl : d2Item
syntax q1Definition : d2Item
syntax f0Atom : d2Item
syntax d2Rule : d2Item
syntax "#check" q1Formula : d2Item
syntax "#query" ident : d2Item

/-!
A positive document can match either grammar. With both entry points
imported, priority 800 puts D2 below D1 at 900, so D1 handles that
document.
-/

syntax (priority := 800) "dsl" "{" (d2Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `d2Item)) : CoreM Unit
    := do
  let mut context : Q1.DefinitionContext := {}
  let mut facts : F0.FactSet := {}
  let mut program := StratifiedProgram.empty
  for item in items do
    match item with
    | `(d2Item| $definition:q1Definition) =>
      context ← context.elabDefinition definition
    | `(d2Item| $declaration:f0Decl) =>
      let signatures ← F0.elabDeclaration context.signatures declaration
      context := { context with signatures }
    | `(d2Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom context.tupleSignatures
        source)
    | `(d2Item| $source:d2Rule) =>
      let rule ← elabRule context.tupleSignatures source
      match stratify (rule :: program.rules) with
      | .ok extended => program := extended
      | .error message => throwErrorAt source message
    | `(d2Item| #check $source:q1Formula) =>
      let formula ← Q1.elabFormula
        { signatures := context.tupleSignatures, scope := [] } source
      logInfoAt item (toString (formula.holds (materialize facts
        program)))
    | `(d2Item| #query $name:ident) =>
      let signature ← F0.lookupRelation context.signatures name
      let closure := materialize facts program
      let answers := match context.definitions[signature.name]? with
        | some body => body.answers signature.labels closure
        | none => closure.tuples signature.name
      logInfoAt item (Utilities.formatAssignments signature.labels
        answers)
    | _ => throwErrorAt item "unrecognized D2 item"

elab_rules : command
  | `(dsl { $[$items:d2Item;]* }) => liftCoreM (elabDocument items)

namespace Examples

/-!
Which of the six reachable pairs end at an allowed destination?
Blocking b removes just (a,b). The pairs (b,c) and (b,d) both survive,
and a can still reach c and d through b. Destination requires both
Edge(src, "b") and Allowed(src, dst) for some src. Only a has an edge
to b, so src must be a. It therefore returns c and d, and the
existential check for d succeeds.

Now predict the same requests after asserting Blocked("d"). Each
request computes a fresh closure from its document prefix. The three
pairs ending at d all fail the absence test. Allowed contains just
(a,c) and (b,c), Destination returns c, and the check for d fails.
-/

dsl {
  def Edge(src, dst);
  def Reach(src, dst);
  def Blocked(node);
  def Allowed(src, dst);
  Edge("a", "b");
  Edge("b", "c");
  Edge("c", "d");
  Blocked("b");
  ∀ x y, Edge(x, y) → Reach(x, y);
  ∀ x y z, Edge(x, y) ∧ Reach(y, z) → Reach(x, z);
  ∀ x z, Reach(x, z) ∧ ¬Blocked(z) → Allowed(x, z);
  def Destination(dst) := ∃ src, Edge(src, "b") ∧ Allowed(src, dst);
  #check ∃ src, (Edge(src, "b") ∧ Allowed(src, "d"));
  #query Destination;
  #query Allowed;
  Blocked("d");
  #check ∃ src, (Edge(src, "b") ∧ Allowed(src, "d"));
  #query Destination;
  #query Allowed;
}

end Examples

end LogicDsl.D2
