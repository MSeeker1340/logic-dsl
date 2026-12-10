import Lean

namespace LogicDsl.Utilities

open Lean

/--
The object language's spelling of an identifier, without Lean's
macro-scope marks.
-/
def identifierName (identifier : Ident) : String :=
  identifier.getId.eraseMacroScopes.toString

/--
The names in source order, with a diagnostic at the second occurrence of
a duplicate.
-/
def distinctNames (identifiers : Array Ident) (duplicate : String →
    MessageData) :
    CoreM (List String) := do
  let mut names := #[]
  for identifier in identifiers do
    let name := identifierName identifier
    if names.contains name then
      throwErrorAt identifier (duplicate name)
    names := names.push name
  return names.toList

end LogicDsl.Utilities
