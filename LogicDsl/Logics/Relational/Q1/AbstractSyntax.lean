set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Who works at the lab? At the end of Chapter 1 we had two facts.

```
Works("alice", "lab")
Works("ben", "clinic")
```

We answered by reading the rows of `Works`. Let's write the question
itself as `Works(person, "lab")`. The quotes around `"lab"` fix the
workplace. The variable `person` marks the place where we can try a
name. Trying `"alice"` gives the first fact above. Trying `"ben"`
gives `Works("ben", "lab")`, which is absent. The answer is `"alice"`.

# Terms and atoms

In Chapter 1 every argument of an atom was an object name. Now an
argument can also be a variable. We call either kind of argument a
*term*. An *assignment* gives a value to each variable we are trying.
With `person` assigned `"alice"`, the first term of our atom gets its
value from that assignment and the second already has its value, `"lab"`.
We can represent the question by keeping the relation name and storing
a term at each argument position.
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

#eval (⟨"Works", [.variable "person", .constant "lab"]⟩ : Atom)

/-!
# Combining atoms into a formula

Who works in New Zealand? Suppose we add one fact, `Located("lab", "nz")`.
Start with Alice. Her employment fact gives us `"lab"` as her workplace,
so we look for `Located("lab", "nz")` and find it. For Ben the same steps
lead us to look for `Located("clinic", "nz")`. We have no such fact.

To write down that test, use a second variable, `org`, for the workplace.
Write `Works(person, org) ∧ Located(org, "nz")`. The conjunction `∧`
requires both atoms to hold. Using `org` in both atoms makes them use
the same value. Pairing Ben's employment fact with the lab's location
would give `org` two different values.

Our question asks for a person. A workplace serves as evidence that
the person qualifies. We can say “there exists a workplace for which
both tests hold” by enclosing the conjunction in a binder for `org`, giving
`∃ org, (Works(person, org) ∧ Located(org, "nz"))`.
We call the whole condition a *formula*. To build its tree in Lean we
need three constructors, one for an atom, one for the conjunction of
two formulas, and one for a binder around a formula.
-/

/-- Conditions built from relation applications. -/
inductive Formula where
  | atom (application : Atom)
  | conj (left right : Formula)
  | exists_ (name : String) (body : Formula)
  deriving Repr

/-!
Build the conjunction first. Its left child says where a person works.
Its right child tests the country of that workplace.
-/

namespace Examples

def staffConditions : Formula :=
  let employment := Formula.atom ⟨"Works", [.variable "person", .variable "org"]⟩
  let location := Formula.atom ⟨"Located", [.variable "org", .constant "nz"]⟩
  .conj employment location

end Examples

/-!
Wrapping this tree in `.exists_ "org"` binds both occurrences of
`org`, since both atoms lie inside its body. The occurrence of `person`
is still *free*, meaning that no binder for `person` encloses it.
This is the place where we can still try Alice or Ben.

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
To give this query a name, we can define a *view* called
`StaffInNewZealand`. Its header lists the variables to report, in the
order their values should appear in each row. Here the header is
`(person)`, the one free variable in our formula. On our three facts
the view has one row, with `"alice"` in its `person` field.
-/

/-- The output variables in header order and the condition on their values. -/
structure View where
  outputs : List String
  body : Formula
  deriving Repr

/-!
For this example the header and body fit together as follows.
-/

#eval ({ outputs := ["person"], body := Examples.staffBody } : View)

/-!
We built the body by putting the conjunction inside the binder. Next
we give the formula a grammar so that Lean can recover that tree when
a document author writes `∃ org, Works(person, org) ∧ Located(org, "nz")`.
-/

end LogicDsl.Q1
