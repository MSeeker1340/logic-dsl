---
type: Theory Article
title: "Finite Relational Instances"
description: "Explains truth in a finite instance as tuple membership and characterizes ground checks after a sequence of assertions and requests."
tags: ["relational-model", "ground-atoms", "insertion"]
timestamp: 2026-11-25T03:41:28Z
---

# Finite relational instances

A relation signature fixes a name and a number of argument positions.
An interpretation gives a relation name its meaning by assigning it a set of
tuples of that length. When the asserted ground facts determine the
interpretation, the set for a name consists exactly of the tuples asserted
under that name. A finite set of assertions gives a finite interpretation
of each relation. Equivalently, collect the tuples across all relations and
keep each tuple with its relation name. This gives a set of ground facts.
The name matters because two relations with the same arity may contain
different tuples. [Abiteboul, Hull, and Vianu, *Foundations of Databases*, §§3.2–3.3](https://webdam.di.ens.fr/Alice/pdfs/Chapter-3.pdf)

Given a declared binary employment relation, a claim supplying just one
argument falls outside its signature. A claim supplying two arguments
has a truth value in the instance. It is true exactly when the employment
relation contains the ordered pair. Thus in an empty employment relation
every admissible ground employment claim is false.

## What does inserting a fact establish?

Fix the signatures and insert one admissible fact into the instance.
The resulting set of facts is the union of the old set with the singleton
containing the inserted fact. A ground claim holds afterward exactly when
it is that fact or already belonged to the old set. In one direction, every
member of the union comes from one of its two sets. In the other, either
membership suffices to put the claim in the union. Repeating the insertion
preserves every answer, since the singleton is already contained in the
updated set.

## Which facts hold at a request?

Consider a sequence in which each use of a relation agrees with a preceding
signature declaration. At any position, the instance contains the initial
facts together with the facts asserted before that position. To see why,
start with the empty sequence. Its instance consists of the initial facts.
Extending the sequence by a declaration makes a name available. A request
observes the instance. Both preserve its facts. Extending the sequence by
an assertion adds exactly the fact specified by the insertion law above.

Consequently, when the initial instance is empty, a ground check succeeds
if and only if the same atom occurred in an earlier assertion. An earlier
check of that atom contributes no fact. An assertion after the check can
change what a subsequent check observes. [Sequential declaration visibility](./scope-and-continuations.md)
