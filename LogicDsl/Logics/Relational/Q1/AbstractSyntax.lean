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
A formula tells us which assignments satisfy a condition. To report
answers as rows, we also need an order for the output variables. A
named *view* pairs a header giving that order with the formula. Call
our view `StaffInNewZealand`. Here the header is
`(person)`, the one free variable in our formula. On our three facts
the view has one row, with `"alice"` in its `person` field.
-/

/-- The output variables in header order and the condition on their values. -/
structure View where
  outputs : List String
  body : Formula
  deriving Repr

/-!
The Lean value for the staffing view pairs its one-column header with
the body we just built.
-/

#eval ({ outputs := ["person"], body := Examples.staffBody } : View)
-- { outputs := ["person"],
--   body := LogicDsl.Q1.Formula.exists
--             "org"
--             (LogicDsl.Q1.Formula.conj
--               (LogicDsl.Q1.Formula.atom
--                 { relation := "Works",
--                   arguments := [LogicDsl.Q1.Term.variable "person", LogicDsl.Q1.Term.variable "org"] })
--               (LogicDsl.Q1.Formula.atom
--                 { relation := "Located",
--                   arguments := [LogicDsl.Q1.Term.variable "org", LogicDsl.Q1.Term.constant "nz"] })) }

/-!
We built the body by putting the conjunction inside the binder. Next
we give the formula a grammar so that Lean can recover that tree when
a document author writes `∃ org, Works(person, org) ∧ Located(org, "nz")`.
-/

end LogicDsl.Q1
