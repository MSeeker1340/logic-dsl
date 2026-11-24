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
build in Lean, F0, needs just enough vocabulary to record a finite collection
of facts. An author declares a relation by naming it and identifying its
positions. In F0 the recorded facts determine the set of tuples for each
declared relation. That set starts empty. Recording a fact adds its tuple,
and recording the same fact twice leaves just one copy in the set.

This gives our first language a question it can answer. Given a declared
relation and an object for each position, have we recorded that fact?
To answer, we will need Lean representations both for what the author
declared and for what the author asserted about particular objects.
-/
