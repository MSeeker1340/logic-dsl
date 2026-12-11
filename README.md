# Logic DSLs in Lean

[Read the book on GitHub Pages](https://mseeker1340.github.io/logic-dsl/)

This book teaches formal logic by building small domain-specific languages in
Lean. It starts with facts about objects and relations, then develops languages
for asking queries, deriving facts, and checking constraints. Each chapter
connects what users write to what it means and how Lean computes answers.
Worked examples run against the implementation, and proofs establish
properties that hold across inputs.

The book assumes familiarity with Lean programming, basic tactics, and
informal reasoning with connectives and quantifiers. It introduces Lean
metaprogramming as the languages require it.

## Chapters

1. [A language for recording facts](https://mseeker1340.github.io/logic-dsl/A-language-for-recording-facts/)
2. [Conjunctive queries](https://mseeker1340.github.io/logic-dsl/Conjunctive-queries/)
3. [Many-sorted facts and queries](https://mseeker1340.github.io/logic-dsl/Many-sorted-facts-and-queries/)
4. [Datalog](https://mseeker1340.github.io/logic-dsl/Datalog/)
5. [Horn programming](https://mseeker1340.github.io/logic-dsl/Horn-programming/)
6. [Relation algebra and model finding](https://mseeker1340.github.io/logic-dsl/Relation-algebra-and-model-finding/)
7. [Description logics](https://mseeker1340.github.io/logic-dsl/Description-logics/)
8. [Graphs](https://mseeker1340.github.io/logic-dsl/Graphs/)

## Read the book in a browser

For a local copy, install Lean through [Elan](https://lean-lang.org/install/),
along with Git, Python 3, and a C compiler with standard C headers
(`build-essential` on Ubuntu). The checked-in toolchain selects Lean 4.35.0.
The first build downloads and compiles Verso.

```sh
git clone https://github.com/MSeeker1340/logic-dsl.git
cd logic-dsl
lake --quiet exe generate-book
python3 scripts/preview-book.py
```

Open the [local book](http://127.0.0.1:8001/). The preview refreshes open tabs
when files in `_out/html-multi` change. Pass `--port` to choose a different
port. In VS Code, you can also run **Tasks: Run Task** and choose **Preview
book**.

## Try a document

Run `lake build` from the repository root. Save this example as `Example.lean`
in the checkout, then open it in a Lean editor or run `lake env lean Example.lean`.

```lean
import LogicDsl.Logics.Relational.F0

dsl {
  def Works(person, org);
  #check Works("alice", "lab"); -- false
  Works("alice", "lab");
  #check Works("alice", "lab"); -- true
  #query Works;                 -- [{person: "alice", org: "lab"}]
}
```

The declaration labels the two positions. The first check returns `false`
because the fact hasn’t been recorded yet. The assertion adds the pair, so
the second check returns `true`. The query lists the recorded tuples with
their argument labels. [Why a ground fact holds](knowledge/theory/finite-relational-instances.md)

The second chapter uses `LogicDsl.Logics.Relational.Q1` to add formula checks
and relation definitions. It runs a query before and after a new employment
fact, then proves when moving an existential binder preserves truth.
[The Q1 program](LogicDsl/Logics/Relational/Q1/Document.lean) ·
[The scope proof](LogicDsl/Logics/Relational/Q1/Laws.lean)

## Contributing

The book starts in [Book.lean](Book.lean) and draws its tutorials from the
[Lean modules](LogicDsl/). Project records and references are in the
[knowledge index](knowledge/index.md).

Install `okflint==0.3.1` and run `git config core.hooksPath .githooks` to enable
the repository hooks. The pre-commit hook checks staged Lean source lines
under `LogicDsl/` for the 72-column limit, validates the knowledge base,
builds Lean, and exports the book. The post-checkout hook refreshes the
export when relevant sources change.

## Publishing

The [Lean CI workflow](.github/workflows/lean_action_ci.yml) builds the book
and deploys `_out/html-multi` on pushes to `main`. For a new repository,
select **GitHub Actions** under **Settings → Pages → Build and deployment →
Source**. Run **Lean Action CI** from the Actions tab to publish an existing
revision of `main`.

## License

The project's Lean code and original documentation are available under the
[MIT License](LICENSE). The bundled theme and fonts carry their own
[license notices](Book/Theme/NOTICE.md).
