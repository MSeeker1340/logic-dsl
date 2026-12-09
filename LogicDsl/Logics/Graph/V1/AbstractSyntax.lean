set_option doc.verso true

namespace LogicDsl.V1

inductive Term where
  | named (name : String)
  | variable (name : String)
  deriving Repr

inductive Formula where
  | atom (subject : Term) (property : String) (object : Term)
  | and (left right : Formula)
  | implies (antecedent consequent : Formula)
  | existsNode (binder : String) (body : Formula)
  deriving Repr

structure Predicate where
  parameters : List String
  body : Formula
  deriving Repr

end LogicDsl.V1
