import LogicDsl.Logics.Relational.F0.Elaboration
import LogicDsl.Logics.Relational.F0.Facts
import Lean.Elab.Command

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
So far we can write a declaration or a ground atom in F0. To use them
together, we still write Lean code to pass the declaration context to the
atom elaborator and insert the resulting atom into the fact set. How could
an author declare relations, assert facts, and ask questions in one F0 program?

Let's put the items in a single `dsl { … }` block and have Lean run them
in order. The author also needs a way to ask for a result. Writing a bare
atom asserts it. To ask “Have we recorded this atom?”, let's write
`#check` followed by the atom. To ask “Which tuples belong to this
relation?”, let's write `#query` followed by its name. The `#` marks a
request, following Lean's convention for commands such as `#eval`.

A check takes the same ground atom that we can assert as a fact. A query
needs only the declared relation name. Both are items inside the block.
The block itself is a Lean *command*, a form we can write at the top level
of a Lean file. The star in its rule repeats the whole parenthesized group.
Each repetition consumes one item and its terminating semicolon.
-/

namespace LogicDsl.F0

open Lean Elab Command

syntax "#check" f0Atom : f0Item
syntax "#query" ident : f0Item
syntax "dsl" "{" (f0Item ";")* "}" : command

/-!
Recall the pattern behind `elabDeclaration` and `elabAtom`.
Each elaborates one piece of syntax and returns the value its caller needs.
At the top level, `elabDocument` composes them. It passes a declaration to
`elabDeclaration` and uses the resulting context to elaborate later atoms.

What should the whole block return? In our DSLs each program resolves its
names in its own context. For example, `def Works(person, org)` introduces
`Works` only inside this block. On success the program's only outward effects
are the answers its requests report. That gives `elabDocument` its result type
`CoreM Unit`. Lean provides source locations and diagnostics through `CoreM`.
`Unit` suffices because the caller needs no F0 value back.
-/

private def elabDocument (items : Array (TSyntax `f0Item)) : CoreM Unit := do
  let mut context : Context := {}
  let mut facts : FactSet := {}
  for item in items do
    match item with
    | `(f0Item| $decl:f0Decl) =>
      context ← elabDeclaration context decl
    | `(f0Item| $source:f0Atom) =>
      let atom ← elabAtom context source
      facts := facts.insert atom
    | `(f0Item| #check $source:f0Atom) =>
      let atom ← elabAtom context source
      logInfoAt item (toString (facts.contains atom))
    | `(f0Item| #query $relation:ident) =>
      let signature ← lookupRelation context relation
      let tuples := facts.tuples signature.name
      let names := tuples.map fun tuple => tuple.map Constant.name
      -- Keep the declaration's field order and quote constants as in a fact.
      -- Sorting the tuples gives the set a repeatable order for display.
      let assignments := names.mergeSort.map fun tuple =>
        let fields := (signature.labels.zip tuple).map fun (label, value) =>
          label ++ ": " ++ reprStr value
        "{" ++ String.intercalate ", " fields ++ "}"
      logInfoAt item ("[" ++ String.intercalate ", " assignments ++ "]")
    | _ => throwErrorAt item "unrecognized F0 item"

/-!
`elab_rules : command` tells Lean what to do when it encounters our block.
In the quotation pattern, `$[ ... ]*` matches the repeated item-and-semicolon
group. The name `items` collects just the captured item nodes into an array.
Lean runs command elaborators in `CommandElabM`. Its `liftCoreM` lets the
command run the `CoreM` computation we wrote above.
-/

elab_rules : command
  | `(dsl { $[$items:f0Item;]* }) => liftCoreM (elabDocument items)

/-!
We can now write the whole employment program in F0. Predict the two
checks on Alice's employment as you read down the block. By the time the
query runs, which people and workplaces should it report? Lean reports each
answer at its request. The comments show the results to compare with your
predictions.
-/

dsl {
  def Works(person, org);
  #check Works("alice", "lab"); -- false
  Works("alice", "lab");
  #check Works("alice", "lab"); -- true
  Works("ben", "clinic");
  #query Works;
  -- [{person: "alice", org: "lab"},
  --  {person: "ben", org: "clinic"}]
}

/-!
Who works at the lab? From the two answers above we can pick the one whose
`org` is `"lab"` and read off its `person`, `"alice"`. We did that selection
ourselves. The labels tell us how to read each answer. How could we ask
the language to find the answers for us, keeping `"lab"` in the second
position of `Works` while leaving the first position open?
-/

end LogicDsl.F0
