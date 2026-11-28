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

open Lean

declare_syntax_cat q1Term
syntax str : q1Term
syntax ident : q1Term

/-!
An atom still has the shape we used in F0. Since each argument can
now be a literal or a variable, the list contains `q1Term` arguments
where the F0 grammar expected strings.
-/

declare_syntax_cat q1Atom
syntax ident "(" q1Term,* ")" : q1Atom

/-!
Parentheses let us group a smaller formula. The category between the
parentheses defaults to a minimum precedence of `0`, so it can contain
any form in that category. The parenthesized formula as a whole gets
Lean's maximum precedence.

We used `∧` for conjunction on paper, so we use it in the grammar as
well. In the schematic chain `t1 ∧ t2 ∧ t3`, each `t` stands for an
operand. Without parentheses, the chain could group as `(t1 ∧ t2) ∧ t3`
or `t1 ∧ (t2 ∧ t3)`. We want a single default grouping, with the
second conjunction inside the first one's right operand. The following
command supplies these three forms to a category. The category recurs
inside its own parentheses and on each side of its own conjunction.
-/

local macro "declare_conjunctive_forms " category:ident : command => do
  let nested ← `(stx| $category:ident)
  let left ← `(stx| $category:ident:36)
  let right ← `(stx| $category:ident:35)
  let atom ← `(syntax q1Atom : $category:ident)
  let group ← `(syntax "(" $nested:stx ")" : $category:ident)
  let conj ← `(syntax:35 $left:stx " ∧ " $right:stx : $category:ident)
  return ⟨mkNullNode #[atom.raw, group.raw, conj.raw]⟩

declare_syntax_cat q1Conjunction
declare_conjunctive_forms q1Conjunction

declare_syntax_cat q1Formula
declare_conjunctive_forms q1Formula

/-!
Lean gives each syntax rule a precedence. The `35` in `syntax:35`
is the precedence of a conjunction as a whole. A number after an
operand's category is a minimum precedence for that operand. Our rule
uses `q1Formula:36` on the left and `q1Formula:35` on the right.

In the left grouping, the outer conjunction would need `t1 ∧ t2`
as its left operand. That inner conjunction has precedence `35`, which
falls short of `36`. The right grouping puts `t2 ∧ t3` in the right
operand, where `35` suffices. That leaves `t1 ∧ (t2 ∧ t3)` as the
grouping of the unparenthesized chain.
[Precedence in *Metaprogramming in Lean 4*](https://leanprover-community.github.io/lean4-metaprogramming-book/main/05_syntax.html#declaration-helpers)

In the staffing formula, the employment and location atoms need the
same `org`. We therefore want the body after `∃ org,` to include the
whole conjunction.
Only `q1Formula` adds the existential rule. When a formula needs both an
organization and a country as witnesses,
we can combine the binders in one prefix. The shorter spelling
`∃ org country, Located(org, country)` stands for
`∃ org, ∃ country, Located(org, country)`.
-/

syntax "∃ " ident+ ", " q1Formula:0 : q1Formula

/-!
Lean's `ident+` requires at least one name. After the comma,
`q1Formula:0` starts a formula parse at minimum precedence `0`.
Lean first reads an atom or another form that can begin a formula.
Then it keeps extending what it has read as long as the next token
and the precedence rules allow a continuation.

In the staffing formula, the body parse first reads `Works(person, org)`.
That is already a formula, but the next token is `∧`. The conjunction
rule can use the atom as its left operand, and the rule's precedence
of `35` meets the body's minimum of `0`. Lean therefore continues
the body parse through `∧ Located(org, "nz")`.

In `(∃ org, Works(person, org)) ∧ Located(org, "nz")`, the next
token after the employment atom is `)`. The body parse ends there
because `)` cannot extend a formula. The parentheses enclose the
quantified formula, and the following `∧` joins that group to the
location atom.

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
Both versions of the staffing condition parse. Chapter 1 checked
relation names and argument counts after parsing. Now that arguments
can also name variables, what else do we need to check?
-/

end LogicDsl.Q1
