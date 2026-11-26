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

F0 already uses quoted strings for constants. We can preserve that
spelling and use identifiers for variables, giving the parser a way
to distinguish the two.
-/

namespace LogicDsl.Q1

declare_syntax_cat q1Term
syntax str : q1Term
syntax ident : q1Term

/-!
An atom still has the shape we used in F0. Since each argument can
now be a literal or a variable, the list contains `q1Term` arguments
where the F0 grammar expected strings.
-/

declare_syntax_cat q1Formula
syntax ident "(" q1Term,* ")" : q1Formula

/-!
We need a way to mark a smaller formula as a unit. Parentheses let
us make that grouping explicit.
-/

syntax "(" q1Formula ")" : q1Formula

/-!
We used `∧` for conjunction on paper, so we use it in the grammar as
well. Without parentheses, `A() ∧ B() ∧ C()` could group as either
`(A() ∧ B()) ∧ C()` or `A() ∧ (B() ∧ C())`. We want a single default
grouping, with the second conjunction inside the first one's right operand.

Lean gives each syntax rule a precedence. The `35` in `syntax:35`
is the precedence of a conjunction as a whole. A number after an
operand's category is a minimum precedence for that operand. Our rule
uses `q1Formula:36` on the left and `q1Formula:35` on the right.

In the left grouping, the outer conjunction would need `A() ∧ B()`
as its left operand. That inner conjunction has precedence `35`, which
falls short of `36`. The right grouping puts `B() ∧ C()` in the right
operand, where `35` suffices. That leaves `A() ∧ (B() ∧ C())` as the
grouping of the unparenthesized chain.
[Precedence in *Metaprogramming in Lean 4*](https://leanprover-community.github.io/lean4-metaprogramming-book/main/05_syntax.html#declaration-helpers)
-/

syntax:35 q1Formula:36 " ∧ " q1Formula:35 : q1Formula

/-!
The staffing formula uses `∃` to bind both occurrences of `org`.
We make the binder's body extend through the whole formula after the
comma by giving it the lowest precedence, `q1Formula:0`.
Parentheses let us end the scope sooner, as in
`(∃ org, Works(person, org)) ∧ Located(org, "nz")`.
Several nested binders can share the same comma, as in `∃ org country, …`.
Lean's `ident+` allows that sequence and requires at least one name.
-/

syntax "∃ " ident+ ", " q1Formula:0 : q1Formula

/-!
Which strings does the grammar accept as formulas? As in Chapter 1,
we can ask `runParserCategory` to parse the entire input, this time
in the `q1Formula` category. Both versions of the staffing formula
should parse, including the one with a shorter binder scope. Removing
the comma after the bound name breaks the quantifier rule, and a final
`∧` leaves the conjunction without a right operand.
-/

namespace Examples

private def readsAsFormula (text : String) : Lean.CoreM Bool := do
  let environment ← Lean.getEnv
  let result := Lean.Parser.runParserCategory environment `q1Formula text
  return result.isOk

#eval readsAsFormula r#"∃ org, Works(person, org) ∧ Located(org, "nz")"#
-- true

#eval readsAsFormula r#"(∃ org, Works(person, org)) ∧ Located(org, "nz")"#
-- true

#eval readsAsFormula "∃ org Works(person, org)"
-- false

#eval readsAsFormula "Works(person, org) ∧"
-- false

end Examples

/-!
The second formula parses even though the `org` in `Located` is outside
the quantifier. Does that occurrence have a binding in the surrounding
context? We need that context when translating the parsed formula.
-/

end LogicDsl.Q1
