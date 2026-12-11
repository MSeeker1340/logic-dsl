import LogicDsl.Logics.Graph.G1.Grammar

set_option doc.verso true

/-!
Scope determines where a bound variable can be used. We write each
existential as {lit}`∃ name, formula`. The body can extend across an
implication, so we parenthesize the whole existential in the antecedent
here. In {lit}`(∃ project, …) → (∃ org, …)`, the project witness belongs
to the antecedent and the organization witness belongs to the
consequent.

V1 reuses the shape of a written G1 triple for atoms, including its
quoted property. We use {lit}`∧` for conjunction and {lit}`→` for
implication. Conjunction binds more tightly than implication. A
definition names the predicate and its parameters, and {lit}`#validate`
names a predicate to check. The block also accepts G1 declarations,
assertions, and triple checks.
-/
namespace LogicDsl.V1

declare_syntax_cat v1Formula
syntax g1Triple : v1Formula
syntax "(" v1Formula ")" : v1Formula
syntax:35 v1Formula:36 " ∧ " v1Formula:35 : v1Formula
syntax:25 v1Formula:26 " → " v1Formula:25 : v1Formula
syntax "∃ " ident ", " v1Formula:0 : v1Formula

declare_syntax_cat v1Definition
syntax "def" ident "(" ident,* ")" " := " v1Formula : v1Definition

declare_syntax_cat v1Item
syntax g1Item : v1Item
syntax v1Definition : v1Item
syntax "#validate" ident : v1Item

/-!
The parser gives us the structure of the formula. Elaboration can
now walk it to check where each variable comes into scope.
-/
end LogicDsl.V1
