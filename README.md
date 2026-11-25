# Logic DSLs in Lean

Build a language for recording facts and asking questions about them. The
first chapter, F0, starts with the mathematical meaning of a relation and
ends with a working DSL embedded in Lean. The implementation is the tutorial.
It assumes basic Lean programming and tactics and introduces Lean's parser
and elaborator as the language needs them. [Start reading F0](LogicDsl/Logics/Relational/F0/AbstractSyntax.lean) · [Chapter reading order](LogicDsl/Logics/Relational/F0.lean)

## Try a document

Run `lake build` from the repository root. The project pins Lean 4.35.0.
Save the following as `Example.lean` in
the checkout and run `lake env lean Example.lean`, or open it in a Lean editor.

```lean
import LogicDsl

dsl {
  def Works(person, org);
  #check Works("alice", "lab"); -- false
  Works("alice", "lab");
  #check Works("alice", "lab"); -- true
  #query Works;                 -- [{person: "alice", org: "lab"}]
}
```

The declaration tells us how to read the two positions. The assertion records
one ordered pair. Each request sees the facts recorded above it in the same
block.
[Document elaborator](LogicDsl/Logics/Relational/F0/Document.lean)

## Read F0 in a browser

From the repository root, build the book with the pinned Lean toolchain
and a C compiler with standard C headers
(`build-essential` on Ubuntu). The first build downloads and compiles Verso.

```sh
lake exe generate-book
lake exe verso-serve --port 8001 --strict-port _out/html-multi
```

Open [the local book](http://127.0.0.1:8001/) and choose “A language for
recording facts.” The chapter presents the five Lean modules in reading order.
[Renderer and source conventions](knowledge/project/overview.md#html-tutorial)

## Project and verification

The [knowledge bundle](knowledge/index.md) contains the language lineage,
theory articles, and [chapter roadmap](knowledge/project/roadmap.md).
The [source overview](knowledge/project/overview.md#source-organization)
describes module boundaries. [AGENTS.md](AGENTS.md) covers development and review.

These commands install the documentation linter, enable the versioned Git hook,
and run the same knowledge validation and Lean build used by CI.

```sh
uv tool install okflint==0.3.1
git config --local core.hooksPath .githooks
bash .githooks/pre-commit
```
