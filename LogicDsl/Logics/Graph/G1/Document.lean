import LogicDsl.Logics.Graph.G1.Elaboration

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A graph document is a sequence of declarations, assertions, and checks.
The {lit}`g1` keyword selects this fragment. The block starts with an
empty context, and {lit}`foldlM` passes the context returned by each
item to the next. A check reports whether the triple belongs to the
graph at that point and returns the same context.
-/
namespace LogicDsl.G1

open Lean Elab Command

syntax "dsl" &"g1" "{" (g1Item ";")* "}" : command

def elabItem (context : Context) (item : TSyntax `g1Item) : CoreM
    Context := do
  match item with
  | `(g1Item| $source:g1Input) => elabInput context source
  | `(g1Item| #check $source:g1Triple) =>
    let triple ← elabTriple context source
    logInfoAt item (toString (context.graph.contains triple))
    return context
  | _ => throwErrorAt item "unrecognized G1 item"

elab_rules : command
  | `(dsl g1 { $[$items:g1Item;]* }) => liftCoreM do
    let _ ← items.foldlM elabItem ({} : Context)

/-!
# A shared workplace

Follow Alice's employment edge in the block below. It ends at the handle
{lit}`workplace`, and the next triple starts there and ends at
{lit}`"nz"`. Which check follows that recorded location edge? Look at
the subject of each request before reading the two results.
-/
dsl g1 {
  def OrgGraph(subject, property, object);
  def workplace;
  OrgGraph("alice", "works_at", workplace);
  OrgGraph(workplace, "located_in", "nz");
  #check OrgGraph(workplace, "located_in", "nz");
  #check OrgGraph("workplace", "located_in", "nz");
}

/-!
The first check returns {lit}`true` because its subject resolves to the
same blank node as the assertion. The second returns {lit}`false`
because its subject is the named term {lit}`"workplace"`. This second
request has named endpoints, so the membership theorem also lets us read
the result as failure of entailment. The first request inspects the
particular node identified by the document's handle.

Later requests will return nodes as answers. They will need a way to
show the distinction that produced these two results.
-/
end LogicDsl.G1
