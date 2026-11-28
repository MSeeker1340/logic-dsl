import LogicDsl.Logics.Relational.Q1.AbstractSyntax
import Std.Data.HashMap
import Std.Data.HashSet

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
Q1S records a sort for each relation position and each existential binder.
Its atoms and terms have the same shape as in Q1.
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

inductive Formula where
  | atom (atom : Q1.Atom)
  | conj (left right : Formula)
  | exists (parameter : Parameter) (body : Formula)
  deriving Repr

/-- A declared relation has a signature and may have a formula body. -/
structure Relation where
  signature : Signature
  body : Option Formula := none
  deriving Repr

/-- The sorts, constant sorts, and relations available at a document item. -/
structure Vocabulary where
  sorts : Std.HashSet SortName := {}
  constants : Std.HashMap String SortName := {}
  relations : Std.HashMap String Relation := {}

end LogicDsl.Q1S
