import Lean.Parser.Extension

/-!
# A written form for facts

We can already represent an employment relation and the claim that Alice
works at the lab using the [Lean structures we built](./AbstractSyntax.lean).
As our descriptions grow, looking through records and lists of constants
makes the claims harder to pick out. How would we read the same declaration
and claim if we wrote them this way?

```text
dsl {
  def Works(person, org);
  Works("alice", "lab");
}
```

The first line inside the braces names the positions once. In the second
we can read who works where just by looking at the names in those positions.
Each line contributes one *item* to the document. Let's give the enclosing
block a single convention for combining items by following each one with a
semicolon, including the last. Then we can work out how to read a declaration
or a fact on its own.

A *surface grammar* gives the rules for writing the constructs of a
language. A *parser* reads text according to those rules and records how
its pieces fit together in a syntax tree. We can extend Lean's parser
with rules of our own. For the declaration in our sketch, use `def` to
introduce a relation name and put its position labels in parentheses.

In Lean, a *syntax category* groups forms that can occur in the same place.
The command `declare_syntax_cat` gives our items a category, and `syntax`
adds a rule to it. Lean registers a category under the name we write, even
inside a `namespace`. Calling it `f0Item` leaves other languages free to
declare categories for their own items. Give declarations their own category,
`f0Decl`, so that later we can pass a whole declaration to its elaborator.
The rule `syntax f0Decl : f0Item` lets a declaration occupy an item position.

Read the declaration rule below from left to right. The quoted pieces give the
literal keyword and punctuation. Lean's `ident` recognizes an identifier.
Lean provides `,*` as shorthand for a comma-separated list of zero or more
elements. So `ident,*` can be empty. For a nonempty list, read one identifier,
then repeat “comma followed by another identifier” as often as needed.
Each comma promises another label.
The category after the colon tells Lean what the whole rule recognizes.
-/

namespace LogicDsl.F0

declare_syntax_cat f0Item
declare_syntax_cat f0Decl
syntax "def" ident "(" ident,* ")" : f0Decl
syntax f0Decl : f0Item

/-!
Read `def Works(person, org)` by hand. The identifier after `def` supplies
the name of the signature. Between the parentheses we find its two labels,
`person` and `org`, in that order. If we drop the comma, the rule allows
no way to read `org` immediately after `person`. If we add a comma after
`org`, the parser expects a third label and finds the closing parenthesis.

We can try these predictions in Lean. The toolchain's `Lean.Parser.Extension`
module, imported above, provides `runParserCategory`. It takes the current
Lean environment (where our grammar rules are registered), the category's
name, and the text. It succeeds if the rule consumes the entire input.

`Lean.CoreM` is Lean's monad for computations that use services from Lean
itself. Here `Lean.getEnv` gives us the environment
in which we just registered our grammar. Read `Lean.CoreM Bool` as “a
computation that Lean can run to produce a Boolean.” A backtick before the
category name passes it as a Lean name, and `isOk` tells us whether parsing
succeeded.
-/

namespace Examples

private def readsAsItem (text : String) : Lean.CoreM Bool := do
  let environment ← Lean.getEnv
  let result := Lean.Parser.runParserCategory environment `f0Item text
  return result.isOk

#eval readsAsItem "def Works(person, org)"
-- Expected output: true

#eval readsAsItem "def Works(person org)"
-- Expected output: false

#eval readsAsItem "def Works(person, org,)"
-- Expected output: false

end Examples

/-!
How shall we write a ground atom? We can again put the relation name first
and give its arguments in parentheses. Here each argument names an object.
Let's write those names as quoted strings, so that a reader can distinguish
a constant from a position label. Lean's `str` recognizes a string literal,
and `str,*` gives us the same comma convention we used for labels.

An atom can serve both as a fact to record and as a claim we want to check.
Give the atom its own category so we can use the same form in both places.
To let the author assert it as a fact, admit an atom as an item.
-/

declare_syntax_cat f0Atom
syntax ident "(" str,* ")" : f0Atom
syntax f0Atom : f0Item

/-!
In `Works("alice", "lab")` the name `Works` supplies the relation field
of our ground atom. The two strings supply, from left to right, the names
of its first and second constants. The parentheses and comma tell the
parser where the arguments are.
We use Lean's raw string delimiters below to include the quotation marks
of the fact exactly as an author would write them.
-/

namespace Examples

#eval readsAsItem r#"Works("alice", "lab")"#
-- Expected output: true

#eval readsAsItem "Works(alice, lab)"
-- Expected output: false

#eval readsAsItem r#"Works("alice")"#
-- Expected output: true

end Examples

/-!
Why does the last input parse? A single string is a valid comma-separated
list. The parser recognizes how each item was written. We can already
work with signatures and ground atoms in Lean. How can we build those
values from the trees our grammar recognizes? Continue with
[translating surface syntax into the F0 AST](./Elaboration.lean).
-/

end LogicDsl.F0
