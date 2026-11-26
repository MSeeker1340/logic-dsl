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

/-- An application of a relation to terms in signature order. -/
structure Atom where
  relation : String
  arguments : List Term
  deriving Repr

#eval (⟨"Located", [.variable "org", .constant "nz"]⟩ : Atom)

/-!
# Combining atoms into a formula

Read the staffing formula from the inside out. Each atom can stand on
its own as a formula. To use `Located(org, "nz")` as a formula, pass
the whole `Atom` value to `Formula.atom`. The parameter is called
`application` because it holds the relation applied to its terms,
including the relation name and the ordered list of arguments.

The conjunction `∧` takes two formulas and forms a new one
that requires both to hold under the same assignment. The existential
quantifier `∃ org` takes that conjunction as its body and asks whether
some choice for `org` makes the body hold. Each step builds a formula,
so the Lean constructors for conjunction and quantification take
`Formula` arguments.
-/

/-- Conditions built from relation applications. -/
inductive Formula where
  | atom (application : Atom)
  | conj (left right : Formula)
  | exists_ (name : String) (body : Formula)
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
Which variables still need values from outside the formula? An occurrence
is *free* if it lies outside every binder for that name. In the
conjunction above, `person` occurs free once and `org` occurs free
twice. Wrapping the conjunction in `.exists_ "org"` binds both
occurrences of `org`. Only `person` still needs an outside value.

We can read the free variable occurrences straight from the tree. At
an atom, read the variable names in argument order. At a conjunction,
append the two lists. At a binder, remove every occurrence of its name
from the body's list. For our conjunction we should get `["person",
"org", "org"]`. After binding `org` we should get just `["person"]`.
-/

/-- The free variable occurrences, with one entry per occurrence. -/
def Formula.freeVariables : Formula → List String
  | .atom application => application.arguments.filterMap fun
      | .constant _ => none
      | .variable name => some name
  | .conj left right => left.freeVariables ++ right.freeVariables
  | .exists_ name body => body.freeVariables.filter (· != name)

namespace Examples

def staffBody : Formula := .exists_ "org" staffConditions

#eval staffBody
-- The result has an existential for org over a conjunction of Works and Located atoms.

#eval (staffConditions.freeVariables, staffBody.freeVariables)
-- The result is (["person", "org", "org"], ["person"]).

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

/-!
We built the body by putting the conjunction inside the binder. Next
we give the formula a grammar so that Lean can recover that tree when
a document author writes `∃ org, Works(person, org) ∧ Located(org, "nz")`.
-/

end LogicDsl.Q1
