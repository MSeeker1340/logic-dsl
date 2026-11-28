import LogicDsl.Utilities.Answers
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

A single `dsl { … }` block gives Lean an order in which to process
the items. A bare atom asserts a fact. We also need two ways to ask
for a result. For “Have we recorded this atom?” we use `#check` followed
by the atom. For “Which tuples belong to this relation?” we use `#query`
followed by its name. The `#` marks a request, following Lean's
convention for commands such as `#eval`.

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
`elabDeclaration` and `elabAtom` each elaborate one piece of syntax
and return the value their caller needs.
At the top level, `elabDocument` composes them. It passes a declaration to
`elabDeclaration` and uses the resulting context to elaborate later atoms.

What should the whole block return? In our DSLs each program resolves its
names in its own context. For example, `def Works(person, org)` introduces
`Works` only inside this block. On success the program's only outward effects
are the answers its requests report. That gives `elabDocument` its result type
`CoreM Unit`. Lean provides source locations and diagnostics through `CoreM`.
`Unit` suffices because the caller needs no F0 value back.

When a query runs, we pass the signature's labels and the tuples'
constant names to `Utilities.formatAssignments`. It puts the labels
in signature order, quotes the values as in a fact, and sorts the
results for display. The tuples passed to the formatter are the answers to the query.
-/

private def elabDocument (items : Array (TSyntax `f0Item)) : CoreM Unit := do
  -- temporary: Lean passes these `let mut` values through `forIn` as a pair.
  -- `context ← elabDeclaration context decl` binds the action's result before
  -- rebinding `context`. `facts := facts.insert atom` rebinds `facts` directly.
  -- Each iteration yields the next pair. Earlier values keep their contents.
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
      -- temporary: The whole check item supplies the range of this information
      -- message. VS Code marks that range with a blue squiggle.
      logInfoAt item (toString (facts.contains atom))
    | `(f0Item| #query $relation:ident) =>
      let signature ← lookupRelation context relation
      let tuples := facts.tuples signature.name
      -- temporary: The whole query item supplies the range for its answer.
      -- Logging returns `()` and elaboration continues with the next item.
      logInfoAt item (Utilities.formatAssignments signature.labels tuples)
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
We can now write the whole employment program in F0. What should
each check on Alice's employment return given the facts recorded so far?
By the time the query runs, which people and workplaces should it report?
Lean reports each answer at its request.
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

-- temporary: Uncomment the block to see Lean underline the second `Works`
-- and report `relation 'Works' is already declared`.
/-
dsl {
  def Works(person, org);
  def Works(person, org);
}
-/

/-!
Who works at the lab? From the two answers above we can pick the one whose
`org` is `"lab"` and read off its `person`, `"alice"`. We did that selection
ourselves. The labels tell us how to read each answer. How could we ask
the language to find the answers for us, keeping `"lab"` in the second
position of `Works` while leaving the first position open?
-/

end LogicDsl.F0
