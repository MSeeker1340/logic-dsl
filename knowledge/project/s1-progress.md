---
type: Module Plan
title: "A Language for Recording Facts"
description: "Records the first chapter's reading order and verified example."
tags: ["f0", "relational-facts", "tutorial"]
timestamp: 2026-12-10T01:31:25Z
---

# A language for recording facts

All five steps passed final review on 2026-11-25. The [final program](../../LogicDsl/Logics/Relational/F0/Document.lean)
checks Alice's employment before and after recording it, yielding `false`
and `true`. Its query reports Alice at the lab and Ben at the clinic. The
closing question asks how to select just the people who work at the lab.

The [library entry point](../../LogicDsl/Logics/Relational/F0.lean) links the
five teaching modules in book order. The modules use only imports from the
host toolchain and the project's own library. The final module embeds the
document as a Lean command and reports its requests through Lean's message log.

## December writing review

The reviewer followed all five sections from the ordered employment pair to
the two labeled answers. The elaboration section now explains how a quotation
recovers the label nodes and why labels must be distinct. The closing
question carries into Q1 as `Works(person, "lab")`. The reviewer signed off on
the five sections and the handoff. The executable listings match `5a525a3`.

The HTML listings show Lean's `#eval` messages in output blocks below the
examples and through Verso's blue message underlines.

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
   Explain constants as object names used in argument positions. Represent
   a ground atom in Lean by its relation name and its ordered list of object
   names. Construct the `Works` signature and Alice's employment atom.
   Check the atom against the signature and try omitting its second argument.
   Build the declaration context to find the signature by name. Pair its labels
   with constants in order, then exchange the arguments and examine the result.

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
   representation using the declaration context from step 2.
   Explain quotation patterns when extracting the pieces of a parsed
   form. Look up the relation and check its argument count. Then give an
   admissible atom a truth value through tuple membership and implement
   insertion and checking. Explain the diagnostic for `Works("alice")` and
   the false result for Alice's full tuple in an empty relation. Check the atom
   again after recording it.

5. **How does a whole document run?** Explain the effect of each item on the
   items that follow it. Implement sequential `dsl { … }` documents, `#check`
   for a ground atom, and `#query` for the tuples of a named relation. Predict
   the results of declaring `Works`, checking Alice's atom, inserting it,
   checking it again, recording Ben's employment, and requesting the relation. Run the document and
   account for both checks and the argument labels in signature order.
   Close with the question of finding values that would make a check succeed.
   [Surface specification](./surface-language-specification.md#facts-and-conjunctive-queries)
