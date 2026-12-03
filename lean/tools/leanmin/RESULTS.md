# leanmin: first run over `lean/Inty`

## What the PR keeps

**Proof edits.** 208 theorems keep shorter proofs, made only by deleting
steps that weren't needed and dropping `simp` arguments that weren't
needed. Their proof text shrinks 4.3%, from 165,117 to 158,046
non-whitespace characters. Over `Inty/*.lean`, that is 355 lines out and
261 in; the 261 include the comments on the kept theorems.

The run also tried replacing steps with one closing tactic (`grind`,
`simp_all`, `simp`, `omega`, `decide`, `rfl`). It had shortened 382
theorems that way (−7.3% of their proof text). A review found the
deletion edits sound but objected to the rest:

- **`grind` was new to the project** (41 uses) and changes between Lean
  releases.
- **The example files lost their readable argument.** AssignSub, PolyAnn,
  MergeScheme and Textbook dropped their `show` steps and the "inference
  rejects it, so it is untyped" step.

So every theorem whose minimization used a closing tactic or dropped a
`show` is back to its original proof (141), as are the example files and
Modes.

The review's smaller points led to 22 more theorems going back:

- **20 theorems** had lost an impossible `match` arm. That leaves the case
  analysis complete for Lean, but no longer visibly so for a reader.
- **`V.app_congr_base`** had lost its explicit case split.
- **`infer_complete_ctor`** had lost a named argument, `(ψ := ...)`, that
  documented an instantiation.

Seven `simp` lists that a dropped argument had joined onto one line, past
100 characters, are wrapped again.

leanmin now never deletes any of these: a `show`, a match arm or a
`case`/`next` alternative, or a named argument. It also keeps a `simp`
list's line breaks when it drops an argument.

A re-run that would trim the 141 restored proofs by deletion only was
stopped. Those proofs are as originally written; `run.sh --no-automation`
would trim them.

## Checks

- **`lake build` passes,** with `warningAsError`. That includes
  `Statements.lean`, which restates every headline theorem and typing
  rule, and `Axioms.lean`, which audits the main theorems' axioms.
- **No statement or definition changed.** `leanmin.py compare` over all
  4,918 constants reports 0 changed, 0 removed and 0 added.
- **No proof gained an axiom.**
- **The project uses no `grind`.**

## The first run, for reference

It took about 4 hours on 4 cores, for about 125,000 checks. Its edits, by
technique:

| Pass | Edits | Characters saved |
|---|---|---|
| `closer-tail`: the tail of a tactic sequence → one closing tactic | 152 | 10,864 |
| `delete`: a proof step that wasn't needed | 240 | 7,450 |
| `simp-args`: a `simp` argument that is used but not needed | 261 | 3,668 |
| `closer-whole`: a whole proof → one closing tactic | 24 | 532 |
| `closer-bullet`: a bullet's body → one closing tactic | 8 | 206 |

Only `delete` and `simp-args` edits remain, in the 208 theorems above. The
most common `simp-args` edit drops `Option.getD_some` beside a hypothesis
`hv : τ.view = some _`. Simp closes that case on its own, so the argument
is used but redundant, which core's `linter.unusedSimpArgs` doesn't flag.

## Unreachable theorems: reported, all kept

Of the 1,623 theorems, 118 aren't used by the roots' proof terms. The
roots are `Statements.lean`, `Examples.lean`, `Axioms.lean`, `Main.lean`,
the leaf result modules, and any name the markdown docs mention.

**Why only 35 count as unused.** Two kinds of use leave no trace in a
proof term:

- **An attribute.** A `@[simp]` lemma proved by `rfl` is used by `simp`
  through unfolding.
- **A tactic argument.** `simp only [foo]`, with `foo` such a lemma, names
  `foo` but the term doesn't.

Removing all 118 broke the build on exactly these, `Ty.ftv_var` and then
`Scheme.toW_open`. Discounting theorems with an attribute and theorems
named in the sources leaves 35 that nothing uses.

**Why they are kept anyway.** A review of their removal found that most
belong somewhere: the top of a family of lemmas whose lower layers exist
only for them, the missing member of a set (`PredEq.four` beside
`three` and `five`), or a result in its own right. `eval_clock_agree` is
the claim README.md makes of the differential test. They are kept, each
with a `-- Kept although nothing in the project uses it yet: ...` comment
saying why. `leanmin.py dead` still lists them; `run.sh --remove-dead`
would delete them.
