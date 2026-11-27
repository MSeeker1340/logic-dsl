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
    (present : source ≠ .missing) : sizeOf (source.getArg index) < sizeOf source := by
  cases source with
  | missing => contradiction
  | node info kind args =>
    by_cases inBounds : index < args.size
    · simp [Syntax.getArg, Array.getD, inBounds]
      have smaller := Array.sizeOf_getElem args index inBounds
      omega
    · cases info <;> simp [Syntax.getArg, Array.getD, inBounds] <;> omega
  | atom info value => cases info <;> simp [Syntax.getArg] <;> omega
  | ident info rawValue value preresolved => cases info <;> simp [Syntax.getArg] <;> omega

/-!
The kind check from a quotation pattern suffices to use the lemma.
A missing node has kind `missing`, so a match against any other
kind tells us that the parent is present.
-/

/-- A successful kind check against a kind other than `missing` gives a smaller argument. -/
theorem sizeOf_getArg_lt_of_kind {source : Syntax} {kind : SyntaxNodeKind} {index : Nat}
    (matched : source.isOfKind kind = true) (kindPresent : kind ≠ `missing) :
    sizeOf (source.getArg index) < sizeOf source := by
  apply sizeOf_getArg_lt
  intro missing
  apply kindPresent
  have matchedKind : source.getKind = kind := by
    simpa [Syntax.isOfKind] using matched
  simpa [missing, Syntax.getKind] using matchedKind.symm

end LogicDsl.Utilities
