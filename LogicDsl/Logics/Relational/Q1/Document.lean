import LogicDsl.Utilities.Answers
import LogicDsl.Logics.Relational.F0.Document
import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.Q1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
We can now find the people who satisfy the staffing formula. In
Chapter 1, `#query` let us retrieve the tuples of a named relation.
To use the same request for the staffing formula, we need a definition
that gives it a name and specifies which variables to report.

An F0 signature already gives us a name and ordered position labels.
In a relation definition, each label also names a free variable in the
formula. We distinguish a definition from a signature alone by putting
`:=` and the formula after the header.

```
def StaffInNewZealand(person) := ∃ org, Works(person, org) ∧ Located(org, "nz");
```

`#query StaffInNewZealand` reports the values of `person` that satisfy
the body using the facts visible at the query's position.
-/

namespace LogicDsl.Q1

open Lean Elab Command
open LogicDsl.Utilities (formatAssignments identifierName)
open LogicDsl.F0 (FactSet)

declare_syntax_cat q1Definition
syntax f0Decl " := " q1Formula : q1Definition

declare_syntax_cat q1Item
syntax f0Decl : q1Item
syntax q1Definition : q1Item
syntax f0Atom : q1Item
syntax "#check" q1Formula : q1Item
syntax "#query" ident : q1Item
syntax (priority := high) "dsl" "{" (q1Item ";")* "}" : command

/-!
A definition's header introduces the names that its body may use free. Each
header name must identify a distinct output position and have a free
occurrence in the body. For example, a body that immediately rebinds
`person` and uses it only under that binder supplies no condition on
the reported `person`. We can detect that after elaborating the
formula by inspecting its free occurrences.

`elabDefinition` follows the pattern of `elabDeclaration`. It takes
the current context and the parsed definition, then returns the extended
context. It reuses F0's declaration elaborator to register the signature
in `signatures` and stores the formula in `definitions` under the same
relation name. Atoms refer to recorded facts, so `baseSignatures` gives
them the signatures of relations without definitions.
-/

private structure DocumentContext where
  signatures : F0.Context := {}
  definitions : Std.HashMap String Formula := {}

private def DocumentContext.baseSignatures (context : DocumentContext) : F0.Context :=
  context.signatures.filter fun name _ => !context.definitions.contains name

private def elabDefinition (context : DocumentContext)
    (source : TSyntax `q1Definition) : CoreM DocumentContext := do
  let `(q1Definition| $header:f0Decl := $formula:q1Formula) := source
    | throwErrorAt source "expected a relation definition"
  let `(f0Decl| def $relation:ident ($outputs:ident,*)) := header
    | throwErrorAt header "expected a relation signature"
  let signatures ← F0.elabDeclaration context.signatures header
  let signature ← F0.lookupRelation signatures relation
  let formulaContext : FormulaContext :=
    { relations := context.baseSignatures, scope := signature.labels }
  let body ← elabFormula formulaContext formula
  let free := body.freeVariables
  for output in outputs.getElems do
    unless free.contains (identifierName output) do
      throwErrorAt output "output variable '{identifierName output}' has no free occurrence in the relation body"
  return { signatures, definitions := context.definitions.insert signature.name body }

/-!
With a place to store each definition, we can now run the items in
document order. Each block starts with an empty vocabulary and fact
set. Each assertion extends the facts visible to subsequent requests. A check starts with
no variable names in scope, so any variable it uses must have a binder
within the formula. Either kind of relation supplies its output labels
through the signature. Its answers come from the formula when there is
a body, or from the recorded tuples when there is none. Both follow the
same formatting path because `formatAssignments` only needs the labels
and values.
-/

private def elabDocument (items : Array (TSyntax `q1Item)) : CoreM Unit := do
  let mut context : DocumentContext := {}
  let mut facts : FactSet := {}
  for item in items do
    match item with
    | `(q1Item| $definition:q1Definition) =>
      context ← elabDefinition context definition
    | `(q1Item| $declaration:f0Decl) =>
      let signatures ← F0.elabDeclaration context.signatures declaration
      context := { context with signatures }
    | `(q1Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom context.baseSignatures source)
    | `(q1Item| #check $source:q1Formula) =>
      let formulaContext : FormulaContext := { relations := context.baseSignatures, scope := [] }
      let formula ← elabFormula formulaContext source
      logInfoAt item (toString (formula.holds facts))
    | `(q1Item| #query $target:ident) =>
      let signature ← F0.lookupRelation context.signatures target
      let answers := match context.definitions[signature.name]? with
        | some body => body.answers signature.labels facts
        | none => facts.tuples signature.name
      logInfoAt item (formatAssignments signature.labels answers)
    | _ => throwErrorAt item "unrecognized Q1 item"

elab_rules : command
  | `(dsl { $[$items:q1Item;]* }) => liftCoreM (elabDocument items)

/-!
What does each request report? `#query StaffInNewZealand` reports
the people who satisfy the definition using the facts at that request.
The header includes `person`, and the body binds `org` locally.
The `#check` asks whether anyone works at the lab. It binds `person`
and returns a truth value.
-/

dsl {
  def Works(person, org);
  def Located(org, country);
  Works("alice", "lab");
  Works("ben", "clinic");
  Located("lab", "nz");
  def StaffInNewZealand(person) :=
    ∃ org, Works(person, org) ∧ Located(org, "nz");
  #query StaffInNewZealand; -- [{person: "alice"}]
  #check ∃ person, Works(person, "lab"); -- true
  Works("bob", "lab");
  #query StaffInNewZealand; -- [{person: "alice"}, {person: "bob"}]
}

/-!
The body of `StaffInNewZealand` uses `org` in both atoms. In the
grammar section, moving a parenthesis changed which atoms were in the
scope of `org`. When can we move an existential across a conjunction
without changing the truth value?
-/

end LogicDsl.Q1
