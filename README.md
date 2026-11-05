# Logic DSLs in Lean

A scaffold for developing logic-based modeling languages with separate surface syntax,
semantic ASTs, elaborators, and ordinary Lean semantics. The project is pinned to
Lean **4.35.0** and has no third-party Lean dependencies.

Language implementations remain planned work, beginning with finite relational
facts and conjunctive queries. Modules will be added as the lineage develops;
the [source overview](knowledge/project/overview.md#source-organization) describes
their intended boundaries.

The [OKF knowledge bundle](knowledge/index.md) is the central project workspace:
start there for the phase roadmap, articles, resources, and development process.
[AGENTS.md](AGENTS.md) contains durable operating guidance.

Build and run the scaffold:

```sh
lake build
lake exe logic-dsl
```

Install the documentation linter and enable the versioned Git hook in a new checkout:

```sh
uv tool install okflint==0.3.1
git config --local core.hooksPath .githooks
```

Run the same verification manually:

```sh
bash .githooks/pre-commit
```

The hook validates the working knowledge bundle and builds the exported scaffold.
CI runs these same checks. The
[development guidance](AGENTS.md) covers code work and article revisions.
