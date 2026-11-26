import Lean

namespace LogicDsl.Utilities

open Lean

/-- Use the object language's spelling, discarding Lean's macro-scope marks. -/
def identifierName (identifier : Ident) : String :=
  identifier.getId.eraseMacroScopes.toString

/-- Read names in source order and report a duplicate at its second occurrence. -/
def distinctNames (identifiers : Array Ident) (duplicate : String → MessageData) :
    CoreM (List String) := do
  let mut names := #[]
  for identifier in identifiers do
    let name := identifierName identifier
    if names.contains name then
      throwErrorAt identifier (duplicate name)
    names := names.push name
  return names.toList

end LogicDsl.Utilities
