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

Read it as “there is an organization where this person works and
which is located in New Zealand.” Suppose the recorded facts are
`Works("alice", "lab")`, `Works("ben", "clinic")`, and `Located("lab", "nz")`.
For Alice, choosing the lab for `org` makes both atoms hold. For Ben,
the employment atom requires the clinic, and we have no fact locating
the clinic in New Zealand. The formula therefore picks out Alice.

# Terms and atoms

Each argument of an atom now needs to say where its value comes from.
A *term* represents that choice. A constant gives an object name
directly. A variable takes its value from an *assignment*, which
specifies the object we are trying for that variable.

In `Located(org, "nz")`, assigning `"lab"` to `org` gives
`Located("lab", "nz")`. A different assignment can change the first
argument while the second stays fixed. To represent the atom, keep
its relation name and store its terms in argument order.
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

Read the staffing formula from the inside out. Each atom can stand on
its own as a formula. To use `Located(org, "nz")` as a formula, pass
its `Atom` value to `Formula.atom`.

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
To build the part of the staffing formula that tests a particular workplace,
put the two atoms under a conjunction. Each occurrence of `org` will then
get its value from the same assignment.
-/

namespace Examples

def staffConditions : Formula :=
  let employment := Formula.atom ⟨"Works", [.variable "person", .variable "org"]⟩
  let location := Formula.atom ⟨"Located", [.variable "org", .constant "nz"]⟩
  .conj employment location

end Examples

/-!
Which variables still need values from outside the formula? For each
variable occurrence in an atom, walk up the tree toward the root of
the formula under consideration. The first existential quantifier
with the same name binds that occurrence. If there is no such
quantifier on the path, the occurrence is *free* in that formula.

`freeVariables` lists the name of each free occurrence in order, so
repeated occurrences produce repeated entries. At an atom, read the
variable names in argument order. At a conjunction, append the right
list to the left list. At a quantifier,
remove every entry matching its name from the body's list. An
occurrence already bound within the body is already absent from that
list. To ask whether a name is free, check whether it occurs at least
once in the result.

In the staffing conjunction, `person` occurs free once and `org`
occurs free twice, giving `["person", "org", "org"]`. Wrapping the
conjunction in `.exists "org"` binds both occurrences of `org` and
leaves `["person"]`.

Consider `∃ org, (Works("alice", org) ∧ (∃ org, Located(org, "nz")))`.
The outer quantifier binds the `org` in `Works`. The inner quantifier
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
To test the staffing condition for Alice, substitute `"alice"` for
each free occurrence of `person`. The result is the closed formula
`∃ org, (Works("alice", org) ∧ Located(org, "nz"))`. Replacing a free
variable with a particular constant is called *instantiation*.

To try a value for a quantifier, instantiate its body. Take the body
`Works("alice", org) ∧ (∃ org, Located(org, "nz"))` from the shadowing
example. Substituting `"clinic"` for `org` in that body changes the
argument of `Works`. The inner `∃ org` still binds the argument of
`Located`, so we stop the substitution at that quantifier. At a
quantifier for any other name, continue into its body.

A constant introduces no variable that a quantifier could bind. If we
substituted the variable `org` for `person` in the staffing condition,
the enclosing `∃ org` would bind the inserted `org`. This is called
*variable capture*. Here we only substitute constants.
-/

/-- Replace occurrences of the given variable in a term with a constant. -/
def Term.substituteConstant (name value : String) : Term → Term
  | .constant original => .constant original
  | .variable original => if original = name then .constant value else .variable original

/-- Replace free occurrences of the given variable with a constant. -/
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
