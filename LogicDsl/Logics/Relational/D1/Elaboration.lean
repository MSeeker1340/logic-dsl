import LogicDsl.Logics.Relational.Q1.Elaboration
import LogicDsl.Logics.Relational.D1.AbstractSyntax
import LogicDsl.Logics.Relational.D1.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Reading the rule gives us syntax for three occurrences of relation
names. To turn them into atoms, we need the signatures for Edge and
Reach and one scope containing x, y, and z. If we omit z from the
prefix, its occurrence in Reach(y, z) already has no binder. We can
detect that before inspecting any edges.

The same Q1 atom elaborator checks every premise and the head. Walking
the body builds the premise list in written order. The prefix supplies
names for later matching. A variable may be in scope even when no
premise supplies its value. For such a binder, evaluation tries each
name in the domain.
-/

namespace LogicDsl.D1

open Lean
open LogicDsl.Utilities (distinctNames)

def elabBinders (binders : Array Ident) : CoreM (List String) :=
  distinctNames binders fun name => m!"duplicate rule binder '{name}'"

private def elabBody (context : Q1.FormulaContext) (source : TSyntax
    `d1Body) :
    CoreM (List Q1.Atom) := do
  match source with
  | `(d1Body| $atom:q1Atom) => return [← Q1.elabAtom context atom]
  | `(d1Body| $atom:q1Atom ∧ $rest:d1Body) =>
    let premise ← Q1.elabAtom context atom
    return premise :: (← elabBody context rest)
  | _ => throwErrorAt source "expected a nonempty sequence of atoms"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/--
Elaborate a positive rule against the signatures visible at this item.
-/
def elabRule (signatures : F0.Context) (source : TSyntax `d1Rule) :
    CoreM Rule := do
  let `(d1Rule| $[∀ $binders:ident*,]? $body:d1Body → $head:q1Atom) :=
    source
    | throwErrorAt source "expected a positive rule"
  let binders := binders.getD #[]
  let scope ← elabBinders binders
  let context : Q1.FormulaContext := { signatures, scope }
  let premises ← elabBody context body
  let head ← Q1.elabAtom context head
  return { binders := scope, premises, head }

end LogicDsl.D1
