import LogicDsl.Utilities.Answers
import LogicDsl.Logics.Relational.F0.Document
import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.Q1.Evaluation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
F0’s `#query Works` retrieved recorded tuples. We now have a second way
to answer a request. When the named relation has a formula body, its
header tells us which values to collect and the body tells us which
tuples to keep. Consider the definition we can now run in a document.

```
def StaffInNewZealand(person) := ∃ org, Works(person, org) ∧ Located(org, "nz");
```

`#query StaffInNewZealand` reports the values of `person` that satisfy
the body using the facts visible at the query's position.

Both chapters use the spelling `dsl { … }`, and a block containing only
ground facts fits both grammars. The higher parser priority makes Lean
try the Q1 command first, so those same facts can occur in a Q1 block.
-/

namespace LogicDsl.Q1

open Lean Elab Command
open LogicDsl.Utilities (formatAssignments)
open LogicDsl.F0 (FactSet)

declare_syntax_cat q1Item
syntax f0Decl : q1Item
syntax q1Definition : q1Item
syntax f0Atom : q1Item
syntax "#check" q1Formula : q1Item
syntax "#query" ident : q1Item
syntax (priority := high) "dsl" "{" (q1Item ";")* "}" : command

/-!
A definition's header puts its output parameters in scope for the body.
An unused parameter leaves its output position unconstrained. Each value
in the active domain can fill that position whenever the body holds.

`DefinitionContext` keeps the declared signatures and the named formulas.
Elaborating a definition checks its header against all declared names.
`tupleSignatures` supplies the relations available to atoms in the body.
-/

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
  let mut context : DefinitionContext := {}
  let mut facts : FactSet := {}
  for item in items do
    match item with
    | `(q1Item| $definition:q1Definition) =>
      context ← context.elabDefinition definition
    | `(q1Item| $declaration:f0Decl) =>
      let signatures ← F0.elabDeclaration context.signatures declaration
      context := { context with signatures }
    | `(q1Item| $source:f0Atom) =>
      facts := facts.insert (← F0.elabAtom context.tupleSignatures source)
    | `(q1Item| #check $source:q1Formula) =>
      let formulaContext : FormulaContext := { signatures := context.tupleSignatures, scope := [] }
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
The lab witnesses the first query for Alice and the existential check.
Ben’s only recorded employer is the clinic, for which we have no
New Zealand location fact. Recording Bob’s employment gives the same
stored formula a second answer at the last request.

The body of `StaffInNewZealand` uses `org` in both atoms. In the
grammar section, moving a parenthesis changed which atoms were in the
scope of `org`. When can we move an existential across a conjunction
without changing the truth value?
-/

end LogicDsl.Q1
