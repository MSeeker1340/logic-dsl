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
Closed checks and named formulas use the tuples in the stratified closure.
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

-- Use the D1 grammar for positive documents when both entry points are imported.
syntax (priority := 800) "dsl" "{" (d2Item ";")* "}" : command

private structure DocumentContext where
  signatures : F0.Context := {}
  definitions : Std.HashMap String Q1.Formula := {}

private def DocumentContext.tupleSignatures (context : DocumentContext) : F0.Context :=
  context.signatures.filter fun name _ => !context.definitions.contains name

private def elabDefinition (context : DocumentContext)
    (source : TSyntax `q1Definition) : CoreM DocumentContext := do
  let `(q1Definition| $header:f0Decl := $formula:q1Formula) := source
    | throwErrorAt source "expected a relation definition"
  let `(f0Decl| def $relation:ident ($_:ident,*)) := header
    | throwErrorAt header "expected a relation signature"
  let signatures ← F0.elabDeclaration context.signatures header
  let signature ← F0.lookupRelation signatures relation
  let body ← Q1.elabFormula { signatures := context.tupleSignatures, scope := signature.labels } formula
  return { signatures, definitions := context.definitions.insert signature.name body }

private def elabDocument (items : Array (TSyntax `d2Item)) : CoreM Unit := do
  let mut context : DocumentContext := {}
  let mut facts : F0.FactSet := {}
  let mut program := StratifiedProgram.empty
  for item in items do
    match item with
    | `(d2Item| $definition:q1Definition) =>
      context ← elabDefinition context definition
    | `(d2Item| $declaration:f0Decl) =>
      let signatures ← F0.elabDeclaration context.signatures declaration
      context := { context with signatures }
    | `(d2Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom context.tupleSignatures source)
    | `(d2Item| $source:d2Rule) =>
      let rule ← elabRule context.tupleSignatures source
      match stratify (rule :: program.rules) with
      | .ok extended => program := extended
      | .error message => throwErrorAt source message
    | `(d2Item| #check $source:q1Formula) =>
      let formula ← Q1.elabFormula { signatures := context.tupleSignatures, scope := [] } source
      logInfoAt item (toString (formula.holds (materialize facts program)))
    | `(d2Item| #query $name:ident) =>
      let signature ← F0.lookupRelation context.signatures name
      let closure := materialize facts program
      let answers := match context.definitions[signature.name]? with
        | some body => body.answers signature.labels closure
        | none => closure.tuples signature.name
      logInfoAt item (Utilities.formatAssignments signature.labels answers)
    | _ => throwErrorAt item "unrecognized D2 item"

elab_rules : command
  | `(dsl { $[$items:d2Item;]* }) => liftCoreM (elabDocument items)

namespace Examples

/-!
The rule for `Allowed` tests whether a reachable endpoint is absent from
the asserted `Blocked` relation.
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
  #check ∃ src, (Edge(src, "b") ∧ Allowed(src, "d")); -- true
  #query Destination; -- [{dst: "c"}, {dst: "d"}]
  #query Allowed;
  -- [{src: "a", dst: "c"}, {src: "a", dst: "d"}, {src: "b", dst: "c"},
  --  {src: "b", dst: "d"}, {src: "c", dst: "d"}]
  Blocked("d");
  #check ∃ src, (Edge(src, "b") ∧ Allowed(src, "d")); -- false
  #query Destination; -- [{dst: "c"}]
  #query Allowed;
  -- [{src: "a", dst: "c"}, {src: "b", dst: "c"}]
}

end Examples

end LogicDsl.D2
