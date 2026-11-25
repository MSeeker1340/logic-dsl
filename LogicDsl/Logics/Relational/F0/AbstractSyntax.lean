import Std.Data.HashMap.Basic

/-!
# A language for recording facts

When we describe some part of the world, we choose what matters for the
questions we want to ask. The subject of our description is its *domain*.
An *object* is an individual thing we distinguish in that domain. Naming
objects lets us refer to the same thing in more than one statement.

What can we say about those objects? A *relation* expresses a property of
one object or a connection among several. To make this precise, let D be
the set of objects in our domain. An *n-tuple* is an ordered sequence of
n objects, and Dⁿ is the set of all such tuples. A relation with n
positions is a subset of Dⁿ. It holds of some objects, taken in a given
order, exactly when their tuple belongs to that subset. Exchanging two
positions can therefore change whether the relation holds.

A relation name lets us refer to one such set. A *fact* names the relation
and the objects in order, asserting that their tuple belongs to the set.

In *logic-based modeling* we choose a vocabulary for a domain, use it to
make statements, and give those statements a precise meaning so that we
can reason about the domain we have described. The first language we will
build in Lean, F0, will let us describe a domain by recording a finite
collection of facts. We will use the recorded facts to determine each
relation's set of tuples. That set starts empty. Recording a fact adds its tuple,
and recording the same fact twice leaves just one copy in the set.

This gives our first language a question it can answer. Given a named
relation and an object for each position, have we recorded that fact?
To answer, we must be able to read a fact and tell which relation it
names and which objects fill its positions. How will we know how many
objects to expect?
-/

/-!
## Representing declarations and statements in Lean

The *abstract syntax* of a language describes the constructs we can build
and the parts each one contains. Each use of a construct has an
*abstract syntax tree* (AST). Its root tells us which construct we have, and
its children give the parts of that construct. A part can in turn have parts
of its own. In Lean we can build these trees directly as values.

The number of positions in a relation is its *arity*. We could let the
first fact to use a new name introduce the relation. Counting the objects
in that fact would give us its arity, and later uses would have to agree
with the count. But suppose the author accidentally leaves an object out
of the first fact. What would tell us that a position was missing?

We want to catch that mistake on the first use and to be able to tell
the reader what belongs in each position. Let's have the author declare
the relation by giving it a name and labeling its positions in order.
Together the name and ordered labels form a *signature*. We can now
read the intended arity from the length of the label list.
-/

namespace LogicDsl.F0

/-- The name of a declared relation and the labels of its positions, in order. -/
structure Signature where
  name : String
  labels : List String

/-!
To say which objects occupy those positions, we need a way to refer to an
individual object. An object name used this way is called a *constant*.
To refer to an object by name, we can store the spelling in a string.
Giving constants a Lean type of their own lets us say exactly what may
occupy an argument position.
-/

/-- An F0 name for an individual object. -/
structure Constant where
  name : String
  deriving DecidableEq

/-!
Applying a relation name to constants gives us a statement about one
particular tuple. We call it an *atom* because it makes a single claim,
and *ground* because every argument names a specific object. Its tree is
shallow. At the root is the relation application, with a name identifying
the relation and an ordered list of constants supplying its arguments.
We can build this expression whether we intend to assert it or ask if it holds.
-/

/-- A relation applied to an ordered list of object names. -/
structure GroundAtom where
  relation : String
  arguments : List Constant
  deriving DecidableEq

/-!
Now we can put the declaration to work. Given a signature and an atom,
check that the atom names the declared relation and supplies one argument
for each label.
-/

/-- Does the atom use the declared name and supply one argument per position? -/
def GroundAtom.fitsSignature (atom : GroundAtom) (signature : Signature) : Bool :=
  let expectedCount := signature.labels.length
  let actualCount := atom.arguments.length
  atom.relation == signature.name && actualCount == expectedCount

/-!
## Finding the signature for an atom

Our check takes two inputs, but the atom itself gives us only the relation's
name and its arguments. Where do we get the signature to check it against?
As we read declarations, we can keep their signatures and look one up by the
name in the atom. The declarations available at a given point form the
*declaration context*. Before the first declaration the context is empty.

A list would let us search the signatures one by one. Since the atom gives
us the name directly, let's use that name as a key in a hash map from Lean's
standard library. A hash map uses the key to narrow down where to look.
Its lookup operation, written `map[key]?`, returns `some` value when the key
is present and `none` when it is absent. The position labels within each
signature still form an ordered list. Lean's `abbrev` gives the map a name
in our language and lets us use its operations directly. With this type,
`{}` denotes the empty map.
-/

/-- The signatures declared so far, available for lookup by relation name. -/
abbrev Context := Std.HashMap String Signature

/-!
What if two declarations give the same name different arities? Later uses
of that name should keep the meaning we gave it. Let's accept a declaration
only when its name is fresh. Passing the current context to `declare` then
gives us either the context to use from that point on or an explanation of
why the declaration failed. Lean's `Except String Context` expresses these
two outcomes.
-/

def Context.declare (context : Context) (signature : Signature) : Except String Context :=
  if context.contains signature.name then
    .error s!"relation '{signature.name}' is already declared"
  else
    .ok (context.insert signature.name signature)

namespace Examples

/-!
To describe employment, declare a relation called `Works`. Its first
position names the person doing the work and its second names the
organization they work for. To say that Alice works at the lab, which
constant should go in each position?
-/

def worksSignature : Signature where
  name := "Works"
  labels := ["person", "org"]

def employment : GroundAtom where
  relation := worksSignature.name
  arguments := [⟨"alice"⟩, ⟨"lab"⟩]

-- Can we find the relation named by the atom before and after the declaration?
#eval show Except String (Bool × Bool) from do
  let before : Context := {}
  let after ← before.declare worksSignature
  let knownBefore := before.contains employment.relation
  let knownAfter := after.contains employment.relation
  return (knownBefore, knownAfter)
-- Expected output: Except.ok (false, true)

/-!
The declaration calls for two arguments. Our atom supplies both. Suppose
we had given only Alice's name on the very first use of `Works`. We could
still build that tree in Lean, but the declared arity would already tell
us that the employment claim is missing an argument.
-/

example : employment.fitsSignature worksSignature = true := rfl

example :
    let missingEmployer : GroundAtom := { employment with arguments := [⟨"alice"⟩] }
    missingEmployer.fitsSignature worksSignature = false := rfl

/-!
The signature also tells us how to read the atom aloud. Pair the first
label, `person`, with the first argument, `"alice"`, and the second label,
`org`, with `"lab"`. We can use these pairs to *pretty-print* the atom,
giving each argument a visible label. First check that the atom fits.
Then `zip` pairs labels and arguments in order, and `reprStr` supplies
the quotes around each object name.
-/

private def prettyAtom (signature : Signature) (atom : GroundAtom) : Option String :=
  if atom.fitsSignature signature then
    let labeledArguments := signature.labels.zip atom.arguments
    let fields := labeledArguments.map fun (label, argument) =>
      label ++ " = " ++ reprStr argument.name
    let contents := String.intercalate ", " fields
    some (atom.relation ++ "(" ++ contents ++ ")")
  else
    none

#eval prettyAtom worksSignature employment
-- Expected output: some "Works(person = \"alice\", org = \"lab\")"

/-!
Exchanging the arguments puts the lab in the worker's position and Alice
in the employer's. Both expressions use the same relation and the same two
names. Lean can decide that their trees differ by comparing the fields
in order, using the equality decisions derived above.
-/

def reversedEmployment : GroundAtom :=
  { employment with arguments := [⟨"lab"⟩, ⟨"alice"⟩] }

example : employment ≠ reversedEmployment := by
  decide

#eval reversedEmployment.fitsSignature worksSignature
-- Expected output: true

/-!
Why does the reversed atom still fit? The labels tell us how to read the two
positions, but both positions accept any constant from the same domain. To
express that the worker must be a person and the employer an organization, we
would need to distinguish kinds of objects, called *sorts*, and specify the
sort each position accepts. We return to this question in the planned chapter
on [many-sorted facts and queries](../../../../knowledge/project/overview.md#many-sorted-facts-and-queries).
-/

end Examples

/-!
We can now write an F0 atom entirely in Lean. Even this short claim asks
the reader to look through a record, a list, and two constant constructors
to see who works where. How could we give authors a more readable way to
write the same tree? Continue with [a written form for facts](./Grammar.lean).
-/

end LogicDsl.F0
