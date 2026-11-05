---
type: Project Reference
title: "Deferred ALC Reference Archive"
description: "Locates the preserved ALC scaffolds and historical design notes for consultation at the description-logic stage."
tags: ["archive", "alc", "provenance"]
timestamp: 2026-11-05T04:55:36Z
---

# Reference location

Local branch: `reference/alc-handoff`.

Commit: `f268fdb78a9a40b7814e25f21f7cd6ee526e99fb`.

Consult this material when developing the description-logic branch, after
specifying that stage's design from the current lineage requirements. It is
historical reference material for selective reuse.

# Contents and provenance

The branch preserves nine available Lean documentation-and-import scaffolds:
the ALC modules, a declaration-aware frontend placeholder, shared satisfaction
and antiquotation placeholders, plus the former import list and inherited design
notes. The original transfer files were absent from the available checkout and
committed history. The archive therefore preserves the surviving scaffolds;
it does not restore a missing implementation.

Preservation evidence (ARC-01, done): all nine Lean files were checked byte-for-byte
against the working files before removal. Both archived public modules built in
a separate checkout (10 jobs). This establishes archive integrity and scaffold
compilation, not implemented language behavior.

# Inspection

Read the saved material without switching the active checkout:

```sh
git show reference/alc-handoff:archive/README.md
git show reference/alc-handoff:archive/alc-design.md
git show reference/alc-handoff:LogicDsl/Logics/Description/ALC/AST.lean
```

The [project log](../project/log.md) records the archival operation and withdrawal
of the earlier design contract. Current stage requirements belong in the
[roadmap](../project/roadmap.md).
