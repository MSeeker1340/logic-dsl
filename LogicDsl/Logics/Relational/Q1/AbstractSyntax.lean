set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A *formula* expresses a condition that we can test against the recorded
facts. In Chapter 1, `#check` asked whether a given ground atom had
been asserted by that point in the document. We also want to ask whether
several facts hold together and agree on a value, even when we do not
know that value in advance. To express such a condition,
we can join atoms with “and” and say “there exists a value” for a
variable they share.

For example, which people work for an organization in New Zealand?
The condition on a person is

```
∃ org, (Works(person, org) ∧ Located(org, "nz"))
```

The formula asks whether there is a New Zealand organization where
the person works. With `Works("alice", "lab")`, `Works("ben", "clinic")`,
and `Located("lab", "nz")` recorded, the lab makes both atoms hold for
Alice. For Ben,
the employment atom requires the clinic, and we have no fact locating
the clinic in New Zealand. The formula therefore picks out Alice.

# Terms and atoms

Each argument of an atom now needs to say where its value comes from.
A *term* represents that choice. A constant gives an object name
directly. A variable takes its value from an *assignment*, which
specifies the object we are trying for that variable.

In `Located(org, "nz")`, assigning `"lab"` to `org` gives
`Located("lab", "nz")`. A different assignment can change the first
argument while the second stays fixed. We therefore keep F0's relation
name and ordered argument list, and let each argument be a `Term`.
-/

namespace LogicDsl.Q1

/-- A literal object name or a variable whose value comes from an assignment. -/
inductive Term where
  | constant (name : String)
  | variable (name : String)
  deriving Repr

/-- A relation name and its arguments in signature order. -/
structure Atom where
  relation : String
  arguments : List Term
  deriving Repr

#eval (⟨"Located", [.variable "org", .constant "nz"]⟩ : Atom)
-- { relation := "Located", arguments := [LogicDsl.Q1.Term.variable "org", LogicDsl.Q1.Term.constant "nz"] }

/-!
# Combining atoms into a formula

The simplest condition we can test is a single atom. That gives us
the first constructor, `Formula.atom`, which lets an `Atom` such as
`Located(org, "nz")` stand on its own as a formula.

The conjunction `∧` takes two formulas and forms a new one
that requires both to hold under the same assignment. The existential
quantifier `∃ org` takes that conjunction as its body and asks whether
some choice for `org` makes the body hold. Each step builds a formula,
so the Lean constructors for conjunction and quantification take
`Formula` arguments.
-/

/-- Conditions built from atoms, conjunction, and existential quantification. -/
inductive Formula where
  | atom (atom : Atom)
  | conj (left right : Formula)
  | exists (name : String) (body : Formula)
  deriving Repr

/-!
A particular workplace qualifies only when the employment and location
atoms both hold. Their conjunction tests them under the same assignment,
so both occurrences of `org` get the same value.
-/

namespace Examples

def staffConditions : Formula :=
  let employment := Formula.atom ⟨"Works", [.variable "person", .variable "org"]⟩
  let location := Formula.atom ⟨"Located", [.variable "org", .constant "nz"]⟩
  .conj employment location

end Examples

/-!
Which variables still need values from outside the formula? A
variable occurrence belongs to the nearest enclosing quantifier with
the same name. If the path from the occurrence to the root contains
no such quantifier, the occurrence is *free* in that formula.

`freeVariables` lists the name of each free occurrence in order, so
repeated occurrences produce repeated entries. Every variable in
an atom is free in that atom. In a conjunction, the free occurrences
from each side are still free, so its list is the left list followed
by the right. A quantifier binds all free occurrences of its name in
the body, so those entries disappear from the list. An occurrence
bound further inside the body was already absent. Membership in the
list tells us whether a name has any free occurrence.

In the staffing conjunction, `person` occurs free once and `org`
occurs free twice, giving `["person", "org", "org"]`. Wrapping the
conjunction in `.exists "org"` binds both occurrences of `org` and
leaves `["person"]`.

What happens when two quantifiers use the same name?
In `∃ org, (Works("alice", org) ∧ (∃ org, Located(org, "nz")))`, the outer quantifier binds the `org` in `Works`. The inner quantifier
binds the `org` in `Located` and *shadows* the outer quantifier within
its own body. The two quantifiers can choose different organizations.
Reading the tree bottom-up, the inner existential contributes `[]`,
the conjunction contributes `["org"]`, and the outer existential
removes that last entry.
-/

/-- The names of free variable occurrences in left-to-right order, with repetitions. -/
def Formula.freeVariables : Formula → List String
  | .atom a => a.arguments.filterMap fun
      | .constant _ => none
      | .variable name => some name
  | .conj left right => left.freeVariables ++ right.freeVariables
  | .exists name body => body.freeVariables.filter (· != name)

namespace Examples

def staffBody : Formula := .exists "org" staffConditions

#eval staffBody
-- LogicDsl.Q1.Formula.exists
--   "org"
--   (LogicDsl.Q1.Formula.conj
--     (LogicDsl.Q1.Formula.atom
--       { relation := "Works", arguments := [LogicDsl.Q1.Term.variable "person", LogicDsl.Q1.Term.variable "org"] })
--     (LogicDsl.Q1.Formula.atom
--       { relation := "Located", arguments := [LogicDsl.Q1.Term.variable "org", LogicDsl.Q1.Term.constant "nz"] }))

#eval (staffConditions.freeVariables, staffBody.freeVariables)
-- (["person", "org", "org"], ["person"])

end Examples

/-!
How can we turn the staffing condition into a test specifically for
Alice? Replacing every free occurrence of `person` with `"alice"`
gives `∃ org, (Works("alice", org) ∧ Located(org, "nz"))`. There are
no free occurrences left, so the result is a *closed* formula.
Replacing a free variable with a particular constant is called
*instantiation*.

Trying a witness for a quantifier also requires instantiation. In
the shadowing example, the outer quantifier's body is
`Works("alice", org) ∧ (∃ org, Located(org, "nz"))`. Trying
`"clinic"` changes the argument of `Works`. The inner `∃ org`
binds the argument of `Located`, which is why substitution stops
there. A quantifier for any other name leaves occurrences of `org`
free wherever they were free in its body.

A constant introduces no variable that a quantifier could bind. If we
substituted the variable `org` for `person` in the staffing condition,
the enclosing `∃ org` would bind the inserted `org`. This is called
*variable capture*. Here we only substitute constants.
-/

/-- The term with the given variable replaced by a constant. -/
def Term.substituteConstant (name value : String) : Term → Term
  | .constant original => .constant original
  | .variable original => if original = name then .constant value else .variable original

/-- The formula with free occurrences of the given variable replaced by a constant. -/
def Formula.substituteConstant (name value : String) : Formula → Formula
  | .atom a =>
    .atom { a with arguments := a.arguments.map (Term.substituteConstant name value) }
  | .conj left right =>
    .conj (left.substituteConstant name value) (right.substituteConstant name value)
  | .exists binder body =>
    .exists binder (if binder = name then body else body.substituteConstant name value)

namespace Examples

#eval staffBody.substituteConstant "person" "alice"
-- LogicDsl.Q1.Formula.exists
--   "org"
--   (LogicDsl.Q1.Formula.conj
--     (LogicDsl.Q1.Formula.atom
--       { relation := "Works", arguments := [LogicDsl.Q1.Term.constant "alice", LogicDsl.Q1.Term.variable "org"] })
--     (LogicDsl.Q1.Formula.atom
--       { relation := "Located", arguments := [LogicDsl.Q1.Term.variable "org", LogicDsl.Q1.Term.constant "nz"] }))

end Examples

/-!
We have been writing formulas on paper and building them by hand in
Lean. Next we give the written notation a grammar so Lean can recover
the same tree from `∃ org, Works(person, org) ∧ Located(org, "nz")`.
-/

end LogicDsl.Q1
