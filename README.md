# Logic DSLs in Lean

This tutorial introduces formal logic through the design and implementation of
small languages in Lean. In logic-based modeling, you describe a domain by
naming objects and relations and making statements about them. Facts describe
what holds in a given situation. Rules let you derive further facts, and
constraints describe which situations are possible.

As you build each language, you decide what its users can say, what their
statements mean, and what answers the language can compute. You then put those
decisions into Lean definitions and executable examples. Where a general
property matters, a proof explains why it holds. The tutorial assumes basic
Lean programming and tactics and introduces metaprogramming along the way.

The first chapter starts with relations and ground facts and builds a
working language for recording and checking them. The second adds variables,
conjunction, and existential binding so a defined relation can find values that
make a formula hold. Both chapters pair the explanations with Lean code
you can run.
[A language for recording facts](LogicDsl/Logics/Relational/F0.lean)
· [Conjunctive queries](LogicDsl/Logics/Relational/Q1.lean)

## Read the book in a browser

The pre-commit hook exports the book to `_out/html-multi`. To export it
manually, run `lake --quiet exe generate-book` from the repository root. The
first build downloads and compiles Verso using Lean 4.35.0. It requires a C
compiler and standard C headers (`build-essential` on Ubuntu).

With `git config core.hooksPath .githooks`, the post-checkout hook also
refreshes the export when switching to a branch or revision with different
book sources, Lake configuration, or Lean toolchain. Git uses the destination
revision's hooks, so run the manual export after switching to a revision that
predates the hook.

Use Python 3 to preview the export.

```sh
python3 scripts/preview-book.py
```

In VS Code, use **Tasks: Run Task**, then choose **Preview book**. The preview
refreshes open tabs when files in `_out/html-multi` change. If port 8001 is in
use, stop the other server or pass `--port` with a different port to the script.

[A language for recording facts](http://127.0.0.1:8001/A-language-for-recording-facts/)
· [Conjunctive queries](http://127.0.0.1:8001/Conjunctive-queries/)

Keep Lean source lines under `LogicDsl/` to 72 columns. Standalone
Markdown links in chapter prose can keep their full URLs. The pre-commit
hook checks the staged source, and the book wraps listings and results
when the viewport is too narrow. Run `python3 scripts/check-lean-width.py`
to check the working tree.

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

Import `LogicDsl.Logics.Relational.Q1` or `LogicDsl` to use formula checks
and relation definitions. The second chapter runs the same defined relation before and after a
new employment fact, then proves when moving an existential binder preserves
truth. [The Q1 program](LogicDsl/Logics/Relational/Q1/Document.lean)
· [The scope proof](LogicDsl/Logics/Relational/Q1/Laws.lean)

## Planned chapters

3. Many-sorted facts and queries
4. Datalog
5. Horn programming
6. Relational modeling
7. Description logics
8. Graphs
