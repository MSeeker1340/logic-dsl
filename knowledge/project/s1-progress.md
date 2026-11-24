---
type: Module Plan
title: "S1 Progress: A Language for Recording Facts"
description: "Tracks the approved F0 tutorial outline, the current Lean section, and its review status."
tags: ["f0", "relational-facts", "tutorial"]
timestamp: 2026-11-24T08:11:21Z
---

# S1 progress

**Current review.** Steps 1 through 3 are approved. Start with the
[modeling vocabulary and abstract syntax](../../LogicDsl/Logics/Relational/F0/AbstractSyntax.lean),
then read [step 3 on surface grammar](../../LogicDsl/Logics/Relational/F0/Grammar.lean).
A document sketch motivates its two item forms.
Lean reads each item on its own, with the surrounding block responsible for
the terminating semicolon. Dropping the comma between labels or the quotes around constants
produces a parse error. A one-argument employment atom parses, motivating
the use of the declaration context in step 4.

## Approved reading order

1. **What is logic-based modeling, and where does F0 begin?** Introduce the
   domain being described and its objects. Define a relation as a set of
   ordered tuples and a fact as an assertion of tuple membership. In F0 the
   recorded facts determine each declared relation's set of tuples. Explain how a
   vocabulary and a meaning for statements support reasoning. Locate F0 in
   the lineage by the question it can answer about a finite collection of
   facts. End by asking how to tell how many objects a relation takes.

2. **How do we represent the constructs in Lean?** Introduce abstract syntax
   as a description of the constructs and their parts, and an abstract syntax
   tree (AST) as a representation of a particular construct. Consider inferring
   arity from the first fact. Motivate explicit signatures by asking how to
   catch an omitted argument on first use and label the positions for a reader.
   Explain constants naming objects and ground atoms
   applying relations to constants. Implement their representations in ordinary
   Lean. Only then construct the first worked example, the `Works` signature
   and an atom about Alice and the lab.
   Use the declared signature to catch a missing argument and print the atom
   with labeled positions. Exchange its arguments and explain why the claim changes.

3. **How can we make the constructs easier to write and read?** The AST already
   gives us a language we can use directly in Lean. As expressions grow, their
   constructor applications take more effort to write and inspect. Introduce a
   surface grammar as the rules for a convenient written form, and a parser as
   the means of recognizing its structure. Define the rules for declarations
   and ground atoms using Lean syntax categories. Trace the parts of
   `def Works(person, org)` and `Works("alice", "lab")` back to the names and
   positions from step 2. Recognizing the form leaves open whether the relation
   has been declared.

4. **How does a written statement acquire meaning in context?** Introduce an
   elaborator as a translation from parsed syntax into the internal
   representation using the declarations in scope. Build the declaration
   context. Explain quotation patterns when extracting the pieces of a parsed
   form. Look up the relation and check its argument count. Then give an
   admissible atom its database meaning through row membership and implement
   insertion and checking. Explain the diagnostic for `Works("alice")` and
   the false result for Alice's full row in an empty relation. Check the row
   again after recording it. Prove that after a successful insertion an
   admissible atom holds exactly when it was inserted or already held.

5. **How does a whole document run?** Explain the effect of each item on the
   items that follow it. Implement sequential `dsl { … }` documents, `#check`
   for a ground atom, and `#query` for the rows of a named relation. Predict
   the results of declaring `Works`, checking Alice's atom, inserting it,
   checking it again, and requesting the relation. Run the document and
   account for both checks and the column labels in signature order.
   Close with the question of finding values that would make a check succeed.
   [Surface specification](./surface-language-specification.md#f0-and-q1)
