import LogicDsl.Logics.Description.O1.AbstractSyntax
import LogicDsl.Logics.Description.O1.Grammar
import LogicDsl.Utilities.Names
import LogicDsl.Utilities.Syntax

set_option doc.verso true
set_option doc.verso.suggestions false

namespace LogicDsl.O1

open Lean

inductive Symbol where
  | concept (expression : Concept)
  | role

structure Context where
  vocabulary : List (String × Symbol) := []

def Context.contains (context : Context) (name : String) : Bool :=
  (context.vocabulary.lookup name).isSome

private def lookupConcept (context : Context) (source : Syntax) (name :
    String) : CoreM Concept :=
  match context.vocabulary.lookup name with
  | some (.concept expression) => pure expression
  | some .role => throwErrorAt source
    "'{name}' is a role, expected a concept"
  | none => throwErrorAt source "unknown concept '{name}'"

def lookupRole (context : Context) (source : Syntax) (name : String) :
    CoreM String :=
  match context.vocabulary.lookup name with
  | some .role => pure name
  | some (.concept _) => throwErrorAt source
    "'{name}' is a concept, expected a role"
  | none => throwErrorAt source "unknown role '{name}'"

private def elabCompactRestriction (context : Context) (source : Ident)
    :
    CoreM (String × Concept) := do
  match source.getId.eraseMacroScopes with
  | .str (.str .anonymous role) filler =>
    return (← lookupRole context source role, ← lookupConcept context
      source filler)
  | _ => throwErrorAt source
    "expected a restriction of the form Role.Concept"

/--
Resolve concept names and check that each restriction uses a declared
role.
-/
def elabConcept (context : Context) (source : TSyntax `o1Concept) :
    CoreM Concept := do
  match source with
  | `(o1Concept| $name:ident) =>
    lookupConcept context name (Utilities.identifierName name)
  | `(o1Concept| ⊤) => return .top
  | `(o1Concept| ⊥) => return .bottom
  | `(o1Concept| ($body:o1Concept)) => elabConcept context body
  | `(o1Concept| ¬ $body:o1Concept) => return .neg (← elabConcept
    context body)
  | `(o1Concept| $left:o1Concept ∧ $right:o1Concept) =>
    return .conj (← elabConcept context left) (← elabConcept context
      right)
  | `(o1Concept| $left:o1Concept ∨ $right:o1Concept) =>
    return .disj (← elabConcept context left) (← elabConcept context
      right)
  | `(o1Concept| ∃ $role:ident . $filler:o1Concept) =>
    return .some (← lookupRole context role (Utilities.identifierName
      role))
      (← elabConcept context filler)
  | `(o1Concept| ∀ $role:ident . $filler:o1Concept) =>
    return .all (← lookupRole context role (Utilities.identifierName
      role))
      (← elabConcept context filler)
  | `(o1Concept| ∃ $restriction:ident) =>
    let (role, filler) ← elabCompactRestriction context restriction
    return .some role filler
  | `(o1Concept| ∀ $restriction:ident) =>
    let (role, filler) ← elabCompactRestriction context restriction
    return .all role filler
  | _ => throwErrorAt source "expected an O1 concept"
termination_by sizeOf source.raw
decreasing_by
  all_goals
    apply Utilities.sizeOf_getArg_lt_of_kind
    · assumption
    · decide

/-- Elaborate a declaration in the preceding vocabulary. Defined
concepts are expanded at each use, so they have no independent
interpretation. -/
def elabDeclaration (context : Context) (source : TSyntax `o1Decl) :
    CoreM Context := do
  match source with
  | `(o1Decl| def $id:ident($labels:ident,*) $[:= $body:o1Concept]?) =>
    let name := Utilities.identifierName id
    if context.contains name then
      throwErrorAt id "duplicate declaration '{name}'"
    let labels ← Utilities.distinctNames labels.getElems (fun label =>
      m!"duplicate label '{label}'")
    let symbol ← match labels, body with
      | [_], none => pure (.concept (.named name))
      | [_], some expression => pure (.concept (← elabConcept context
        expression))
      | [_, _], none => pure .role
      | [_, _], some _ => throwErrorAt id
        "only concepts can have a definition"
      | _, _ => throwErrorAt id
        "expected one label for a concept or two for a role"
    return { vocabulary := (name, symbol) :: context.vocabulary }
  | _ => throwErrorAt source "expected an O1 declaration"

def elabInclusion (context : Context) (source : TSyntax `o1Inclusion) :
    CoreM Inclusion := do
  match source with
  | `(o1Inclusion| $sub:o1Concept ⊑ $sup:o1Concept) =>
    return ⟨← elabConcept context sub, ← elabConcept context sup⟩
  | _ => throwErrorAt source "expected a concept inclusion"

end LogicDsl.O1
