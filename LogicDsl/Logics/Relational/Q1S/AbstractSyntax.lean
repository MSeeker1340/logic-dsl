import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import Std.Data.HashMap
import Std.Data.HashSet

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A *sort* is a named kind of object. A many-sorted language assigns
each constant a sort and specifies the required sort at each relation
position. Q1's position labels help us read a tuple. A required sort
gives the checker a condition it can enforce even when the relation has
no facts. When two positions use the same variable binding, they must
agree on the sort of the one object that variable will stand for.

Suppose `Works` takes a person and an organization, in that order,
and `Located` takes an organization and a country. Take `alice` to be
a person, `lab` an organization, and `nz` a country. In
`Works(person, org) ∧ Located(org, country)`, both occurrences of
`org` can stand for the lab because both positions take organizations.
Using a single `x` for `person` and `country` would require it to stand
for an object of two different sorts. This check is about the signature.
Whether an assignment actually satisfies the formula still depends on
the facts.

A signature therefore keeps a label and a required sort together at
each position, in argument order. Q1S represents sort names as strings.
-/

namespace LogicDsl.Q1S

abbrev SortName := String

structure Parameter where
  label : String
  sort : SortName
  deriving Repr

structure Signature where
  name : String
  parameters : List Parameter
  deriving Repr

/-- The position labels, in the order used by tuples. -/
def Signature.labels (signature : Signature) : List String :=
  signature.parameters.map Parameter.label

/-!
An existential needs the variable's name to extend an assignment and its
sort to choose which objects to try. A definition's output parameters
need those same two pieces of information to enumerate answers. Both
use `Parameter`, with the variable name in the `label` field.

Atoms still record an application of a relation to an ordered list of
terms. The signature supplies the positional sorts, and a term still
only has to distinguish a reference to a constant from a reference to
a variable. We can use Q1's atom and term types. In the new formula
tree, the existential constructor stores a full parameter with its
body.
-/

inductive Formula where
  | atom (atom : Q1.Atom)
  | conj (left right : Formula)
  | exists (parameter : Parameter) (body : Formula)
  deriving Repr

/-!
As in Q1, a named query can retrieve recorded facts or compute answers
from a definition. We keep a signature in both cases and attach the
formula when the relation has a body. Atoms refer to fact relations,
so evaluation resolves the terms under the assignment and tests the
resulting ground atom for membership in F0's fact store.
-/

/-- A declared relation has a signature and may have a formula body. -/
structure Relation where
  signature : Signature
  body : Option Formula := none
  deriving Repr

/-!
To check each item, we need to know which sort names have been declared,
what sort each constant has, and which signature belongs to a relation.
The document context keeps those declarations available by name. Each
constant name has one sort throughout the document. The surface syntax
must give the modeler a way to supply these declarations.
-/

/--
The sorts, constant sorts, and relations available at a document item.
-/
structure Context where
  sorts : Std.HashSet SortName := {}
  constants : Std.HashMap String SortName := {}
  relations : Std.HashMap String Relation := {}

end LogicDsl.Q1S
