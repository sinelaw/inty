# leanmin: proof minimization for the Lean model

`leanmin` makes the proofs under `lean/Inty` smaller without changing what
they prove. It never edits a statement, a definition, `Statements.lean` or
`Axioms.lean`. Every edit is checked by Lean before it is kept.

## How an edit is checked

`leanmin-server` (`LeanMin/Server.lean`) elaborates a file once and keeps the
command state before every command. To check a candidate proof, it
re-elaborates only that one command in the saved state. That takes
milliseconds instead of a whole-file rebuild, and the check is the same as
`lake build`'s:

- **Same machinery.** The same elaborator, kernel and linters run, with
  the project's `warningAsError`. A new warning, such as an unused
  variable or `sorry`, rejects the candidate.
- **No new axioms.** The candidate's axioms, from `collectAxioms`, must be
  a subset of the original proof's. A proof of a theorem whose audit
  excludes `Classical.choice` can't come to use it, for example through
  `grind`.
- **Not slower.** The candidate must elaborate within
  `time-factor × original + time-slack` (2× + 100 ms by default), and is
  cancelled past a timeout.
- **Smaller.** The candidate must be strictly smaller, measured in
  non-whitespace, non-comment characters of the proof. Deleting a comment
  never counts as progress.

Edits are applied greedily, one at a time, until no more apply. A candidate
that failed is not retried.

## Techniques

These are the cheap, symbolic, check-and-keep passes from the literature
and from Lean and Mathlib tooling. Sources include Mathlib's
`TacticAnalysis` linters (`terminalToGrind`, `tryAtEachStep*`), Lean core's
`linter.extra.*`, delta debugging as in `lean-minimizer` and
`coq-bug-minimizer`, ProofOptimizer's symbolic pre-pass, and the
deterministic cleanup passes of the Lean Refactor Arena entries.

| Pass | What it tries |
|---|---|
| `closer-whole` | Replace the whole proof with one closing tactic: `rfl`, `simp`, `omega`, `simp_all`, `decide` or `grind`. |
| `closer-tail` | Replace the tail of a tactic sequence, from some step to the end of its block, with one closing tactic. |
| `closer-bullet` | Replace a `·` bullet's whole body with one closing tactic. |
| `delete` | Delete one proof step: a tactic line with its continuation and children. Includes the first tactic of a `·` bullet. This is 1-minimal delta debugging. |
| `simp-args` | Drop one argument of a `simp`/`simp only`/`simp_all`/`simpa`/`dsimp` list, or the whole list of a non-`only` simp. Core's `linter.unusedSimpArgs` already removes unused arguments; this pass removes *used* ones that simp can do without. |
| `dead` | Delete theorems no root depends on. Roots are `Statements.lean`, `Examples.lean`, `Axioms.lean`, `Main.lean`, the leaf result modules, and any name the markdown docs mention. Dependencies are read from the elaborated proof terms (`leanmin-deps`). A `mutual` block is kept or dropped as a whole. |

`--no-automation` keeps only the passes that delete (`delete`,
`simp-args`). Theorems slower than `--big-ms` (3 s) get only those passes.

## Running it

Run from `lean/`, after `lake build`:

```sh
(cd tools/leanmin && lake build)
python3 tools/leanmin/leanmin.py snapshot before.json   # every constant's statement/definition hash
python3 tools/leanmin/leanmin.py minimize --jobs 4       # edits Inty/*.lean in place
python3 tools/leanmin/leanmin.py dead [--remove]         # report (or delete) unreachable theorems
lake build                                               # the real check, incl. Statements and Axioms
python3 tools/leanmin/leanmin.py snapshot after.json
python3 tools/leanmin/leanmin.py compare before.json after.json
```

`compare` fails if any statement or definition changed, or if a constant
appeared. It lists the theorems that were removed.
