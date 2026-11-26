import LogicDsl.Logics.Relational.F0.Grammar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
A formula tree makes the grouping explicit. To write the same formula
on one line, we need a grammar that tells the parser where each operand
ends. In the staffing formula, how far does the binder for `org` reach?

```
∃ org, Works(person, org) ∧ Located(org, "nz")
```

Term syntax gives the parser a way to distinguish each variable from a
constant. An identifier names a variable, and a string literal names an
object. Reuse F0's argument-list pattern with terms where the ground atom
rule requires strings. The formula category also admits parentheses, so
an author can mark a smaller formula as a unit.
-/

namespace LogicDsl.Q1

declare_syntax_cat q1Term
syntax str : q1Term
syntax ident : q1Term

declare_syntax_cat q1Formula
syntax ident "(" q1Term,* ")" : q1Formula
syntax "(" q1Formula ")" : q1Formula

/-!
An atom and a parenthesized formula now have a spelling. To write a
conjunction or a binder we need rules for the operator and its operands.
A document author can write either `∧` or `and`, and either `∃` or
`exists`. Give the spellings of each operator one syntax category. The
`(behavior := both)` setting lets Lean try keyword rules even when the
next token also looks like an identifier. In these categories `&"and"`
and `&"exists"` match the words without reserving new Lean identifiers.
That lets an existing signature still use a label such as `and`.

The operator spelling tells us which constructor to use. When several
operators appear together, the parser must also decide which operands
belong to each one. For a chain of conjunctions we choose to group from
the right, so `A() ∧ B() ∧ C()` means `A() ∧ (B() ∧ C())`. Lean's
precedence levels encode that choice. The conjunction rule has level
35. Its left operand requires at least 36, while its right accepts
35, so only the right can itself be an unparenthesized conjunction.

After a binder's comma, `q1Formula:0` accepts a whole formula. In the
employment example the binder reaches both atoms. Writing
`(∃ org, Works(person, org)) ∧ Located(org, "nz")` closes the binder
before the second atom. The parser accepts either shape.
-/

declare_syntax_cat q1And (behavior := both)
syntax " ∧ " : q1And
syntax &"and" : q1And

declare_syntax_cat q1Exists (behavior := both)
syntax "∃ " : q1Exists
syntax &"exists" : q1Exists

syntax:35 q1Formula:36 q1And q1Formula:35 : q1Formula
syntax q1Exists ident+ ", " q1Formula:0 : q1Formula

/-!
We can check the grouping before giving either operator a meaning.
With either spelling, the staffing formula should have a binder at its
root and a conjunction for its body. Closing the parentheses after
the employment atom should put the conjunction at the root instead.
As in Chapter 1, a quotation constructs the parsed tree and a quotation
pattern inspects its shape. The pattern for a binder below captures
its whole body. The inner pattern asks whether that body is a conjunction.
When a rule uses `ident+` for one or more names, the matching splice
`$names:ident*` captures the sequence Lean found.
-/

open Lean

namespace Examples

private def binderOverConjunction (source : TSyntax `q1Formula) : Bool :=
  match source with
  | `(q1Formula| $_:q1Exists $_:ident*, $body:q1Formula) =>
    match body with
    | `(q1Formula| $_:q1Formula $_:q1And $_:q1Formula) => true
    | _ => false
  | _ => false

#eval show CoreM Bool from do
  let source ← `(q1Formula| ∃ org, Works(person, org) ∧ Located(org, "nz"))
  return binderOverConjunction source
-- Expect true

#eval show CoreM Bool from do
  let source ← `(q1Formula| exists org, Works(person, org) and Located(org, "nz"))
  return binderOverConjunction source
-- Expect true

#eval show CoreM Bool from do
  let source ← `(q1Formula| (∃ org, Works(person, org)) ∧ Located(org, "nz"))
  return binderOverConjunction source
-- Expect false

end Examples

/-!
The last example is a valid syntax tree. In its right atom the occurrence
of `org` lies outside the binder, so its meaning depends on what names
the author has supplied around the formula. We need to check that context
when translating the tree.
-/

end LogicDsl.Q1
