---
name: reader-context-review
description: Review tutorial or explanatory text in reading order and map each concept to its first mention, first use, actual introduction, and rationale. Use to identify gaps in what the reader is expected to know.
---

# Reader-context review

The review follows what a first-time reader can know at each point in the text. A term, feature, or mechanism is introduced when the reader can see what need gives rise to it and what it means in the passage. A name, a polished sentence, or a later explanation alone does not supply that context.

## Reading pass

1. Establish the audience's stated background and the actual reading order. For an excerpt, include the lead-in and any explicitly assigned prerequisites. For a rendered tutorial, follow the order the reader sees, including headings, examples, code, outputs, captions, and transitions. Project notes, imports, and later sections can help locate an explanation. They do not count as prior knowledge unless the text makes them part of the reader's route.
2. Keep a running account of what the reader can explain and use. For each new term, construct, rule, API, or design choice, identify its first mention and the first point that depends on it. At every dependent occurrence, ask what earlier passage enables the reader to make sense of it. Revisit a familiar name when its meaning or role changes. For example, an established declaration form does not establish a later extension that gives declarations bodies.
3. Check the introduction itself. The reader should encounter the problem, question, or example that calls for the new concept, followed by enough explanation to understand the first use. A question can assume an unexplained feature just as easily as a statement can. An explicitly tentative sketch can introduce an idea if its role is clear and the reader can follow it with the context already provided. Track that idea as tentative until the text develops it.
4. Finish the full requested reading pass. Track repeated uses of concepts that surfaced too early and where the missing explanation eventually arrives. Also check whether later passages depend on features that are only proposed, or on mechanisms whose roles were never established. Review what each passage expects the reader to infer instead of searching only for particular words or sentence forms.

## Concept map for the author

Produce one row for every concept introduced or newly relied on in the reviewed text, including concepts introduced successfully. Order rows by the reader's first encounter, including implicit use. A familiar concept with a new role gets its own row. State the assumed audience and reading order above the map.

| Concept or new role | First mention and first reliance | Actual introduction and rationale | Dependent passages and proposed repair |
| --- | --- | --- | --- |

- **First mention and first reliance** gives the location and a short phrase or construct for each. If the same passage does both, one location suffices. A preview is identified as such.
- **Actual introduction and rationale** locates where the text explains what the concept means and summarizes the problem or example that motivates it in one sentence. When meaning or rationale is missing, identify which is missing. When either arrives after the first use, give its actual location. For a prerequisite, cite the earlier passage or the stated audience background.
- **Dependent passages and proposed repair** records the locations that rely on an unresolved introduction, what each expects the reader to infer, and the smallest plausible repair. Related occurrences can share a row. For a concept introduced in time, this column can be empty.

Locations should let the author find the passage directly, using a file and line, a section and quoted phrase, or a page and paragraph. The map describes the text as written. Proposed repairs are for the author's consideration unless revisions are also requested.
