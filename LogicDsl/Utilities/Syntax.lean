import Lean

namespace LogicDsl.Utilities

open Lean

/-!
A quotation pattern checks the kind of a syntax node before obtaining
its children with `Syntax.getArg`. For a recursive walk, we need the
size of each child to be smaller than the parent's.

An in-bounds argument is smaller than its array of siblings, which
is itself part of the parent. For an out-of-bounds index or a value
with no children, `getArg` returns `Syntax.missing`. This is smaller
than any syntax value other than `missing` itself.
-/

private theorem sizeOf_getArg_lt (source : Syntax) (index : Nat)
    (present : source ≠ .missing) : sizeOf (source.getArg index) <
      sizeOf source := by
  cases source with
  | missing => contradiction
  | node info kind args =>
    by_cases inBounds : index < args.size
    · simp [Syntax.getArg, Array.getD, inBounds]
      have smaller := Array.sizeOf_getElem args index inBounds
      omega
    · cases info <;> simp [Syntax.getArg, Array.getD, inBounds] <;>
      omega
  | atom info value => cases info <;> simp [Syntax.getArg] <;> omega
  | ident info rawValue value preresolved => cases info <;> simp
    [Syntax.getArg] <;> omega

/-!
The kind check from a quotation pattern suffices to use the lemma.
A missing node has kind `missing`, so a match against any other
kind tells us that the parent is present.
-/

/--
A successful kind check against a kind other than `missing` gives a
smaller argument.
-/
theorem sizeOf_getArg_lt_of_kind {source : Syntax} {kind :
    SyntaxNodeKind} {index : Nat}
    (matched : source.isOfKind kind = true) (kindPresent : kind ≠
      `missing) :
    sizeOf (source.getArg index) < sizeOf source := by
  apply sizeOf_getArg_lt
  intro missing
  apply kindPresent
  have matchedKind : source.getKind = kind := by
    simpa [Syntax.isOfKind] using matched
  simpa [missing, Syntax.getKind] using matchedKind.symm

private theorem mem_getEvenElems {items : Array α} {item : α}
    (member : item ∈ items.getEvenElems) : item ∈ items := by
  let step (state : Bool × Array α) (next : α) :=
    if state.1 then (false, state.2.push next) else (true, state.2)
  have fromInput (input : List α) (even : Bool) (kept : Array α) :
      item ∈ (input.foldl step (even, kept)).2 → item ∈ kept ∨ item ∈
        input := by
    induction input generalizing even kept with
    | nil => simp
    | cons next rest ih =>
      cases even <;> simp only [List.foldl_cons, step,
        Bool.false_eq_true, ↓reduceIte,
        List.mem_cons]
      · exact fun member => (ih true kept member).imp id Or.inr
      · simpa only [Array.mem_push, or_assoc] using ih false (kept.push
        next)
  change item ∈ (items.foldl step (true, #[])).2 at member
  rw [← Array.foldl_toList] at member
  simpa using fromInput items.toList true #[] member

private theorem sizeOf_lt_of_mem_getArgs {parent child : Syntax}
    (member : child ∈ parent.getArgs) : sizeOf child < sizeOf parent :=
      by
  cases parent with
  | node info kind args =>
    change child ∈ args at member
    have smaller := Array.sizeOf_lt_of_mem member
    simp only [Syntax.node.sizeOf_spec]
    omega
  | missing => exact (Array.not_mem_empty child member).elim
  | atom _ _ => exact (Array.not_mem_empty child member).elim
  | ident _ _ _ _ => exact (Array.not_mem_empty child member).elim

/--
Each element of a separated syntax list is smaller than the list node.
-/
theorem sizeOf_sepElem_lt {parent item : Syntax} (member : item ∈
    parent.getSepArgs) :
    sizeOf item < sizeOf parent := by
  exact sizeOf_lt_of_mem_getArgs (mem_getEvenElems member)

end LogicDsl.Utilities
