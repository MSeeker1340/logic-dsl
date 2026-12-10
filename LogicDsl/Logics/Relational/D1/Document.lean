import LogicDsl.Logics.Relational.D1.Elaboration
import LogicDsl.Logics.Relational.D1.Evaluation
import LogicDsl.Utilities.Answers
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Each request closes the facts under the rules visible at that point. A
check tests a closed Q1 formula on that closure. Q1 variables range
over names occurring in the resulting facts. A name mentioned only in
a rule can thus be available to a rule binder without becoming a
witness for a Q1 request. A formula definition stores its output
labels and body for evaluation at each named query. Atoms in formulas
and rules refer to the relations whose tuples can be asserted or
derived.
-/

namespace LogicDsl.D1

open Lean Elab Command

declare_syntax_cat d1Item
syntax f0Decl : d1Item
syntax q1Definition : d1Item
syntax f0Atom : d1Item
syntax d1Rule : d1Item
syntax "#check" q1Formula : d1Item
syntax "#query" ident : d1Item

/-!
Earlier fragments can keep handling documents in their own grammar.
-/

syntax (priority := 900) "dsl" "{" (d1Item ";")* "}" : command

private def elabDocument (items : Array (TSyntax `d1Item)) : CoreM Unit
    := do
  let mut context : Q1.DefinitionContext := {}
  let mut facts : F0.FactSet := {}
  let mut rules : List Rule := []
  for item in items do
    match item with
    | `(d1Item| $definition:q1Definition) =>
      context ← context.elabDefinition definition
    | `(d1Item| $declaration:f0Decl) =>
      let signatures ← F0.elabDeclaration context.signatures declaration
      context := { context with signatures }
    | `(d1Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom context.tupleSignatures
        source)
    | `(d1Item| $source:d1Rule) =>
      rules := (← elabRule context.tupleSignatures source) :: rules
    | `(d1Item| #check $source:q1Formula) =>
      let formula ← Q1.elabFormula
        { signatures := context.tupleSignatures, scope := [] } source
      logInfoAt item (toString (formula.holds (materialize facts
        rules)))
    | `(d1Item| #query $name:ident) =>
      let signature ← F0.lookupRelation context.signatures name
      let closure := materialize facts rules
      let answers := match context.definitions[signature.name]? with
        | some body => body.answers signature.labels closure
        | none => closure.tuples signature.name
      logInfoAt item (Utilities.formatAssignments signature.labels
        answers)
    | _ => throwErrorAt item "unrecognized D1 item"

elab_rules : command
  | `(dsl { $[$items:d1Item;]* }) => liftCoreM (elabDocument items)

namespace Examples

/-!
Follow the requests in order. Before the rules, Reach is empty. Can
the stored Destination formula already find a path starting with an
edge from a? Its only possible first step is to b, and there is no
Reach tuple from b yet. After the two rules, b reaches c and d. Those
are the two destinations. The check for a path to d through an
intermediate vertex now succeeds with b, and the final query lists all
six paths.
-/

dsl {
  def Edge(src, dst);
  def Reach(src, dst);
  Edge("a", "b");
  Edge("b", "c");
  Edge("c", "d");
  #check Reach("a", "d");
  def Destination(dst) := ∃ via, Edge("a", via) ∧ Reach(via, dst);
  #query Destination;
  ∀ x y, Edge(x, y) → Reach(x, y);
  ∀ x y z, Edge(x, y) ∧ Reach(y, z) → Reach(x, z);
  #check Reach("a", "d");
  #check ∃ via, (Edge("a", via) ∧ Reach(via, "d"));
  #query Destination;
  #query Reach;
}

/-!
The next rule binds a name that occurs only in its head. Ready()
supplies one empty tuple, so its premise holds even though the domain
contains no object names. How many values can node take? Initially
there are none. Asserting Vertex("a") supplies one at the next
request, and completion now produces Candidate("a").
-/

dsl {
  def Ready();
  def Vertex(node);
  def Candidate(node);
  Ready();
  ∀ node, Ready() → Candidate(node);
  #query Candidate;
  Vertex("a");
  #query Candidate;
}

end Examples

end LogicDsl.D1
