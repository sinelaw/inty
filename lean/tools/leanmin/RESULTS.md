# leanmin: first run over `lean/Inty`

Run on 2026-12-03 with the defaults (4 workers, automation on, a time
budget of 2× + 100 ms per theorem). Commit `1c85211` holds the proof
edits.

## Result

| | Before | After |
|---|---|---|
| Lines in `Inty/*.lean` | 40,229 | 39,662 (−567) |
| Bytes | 1,969,170 | 1,938,553 (−30,617) |
| Proof text of the 382 changed theorems, without whitespace | 311,957 chars | 289,237 chars (−7.3%) |
| `lake build`, elapsed | 2m54s | 2m46s (2m41s after removing dead theorems) |
| `lake build`, CPU (user) | 6m35s | 5m43s |

The minimize step took about 4 hours on 4 cores, for about 125,000 checks.
InferComplete took about 2.2 h of that and Soundness about 1.6 h.

The edits, by technique:

| Pass | Edits | Characters saved |
|---|---|---|
| `closer-tail`: the tail of a tactic sequence → one closing tactic | 152 | 10,864 |
| `delete`: a proof step that wasn't needed | 240 | 7,450 |
| `simp-args`: a `simp` argument that is used but not needed | 261 | 3,668 |
| `closer-whole`: a whole proof → one closing tactic | 24 | 532 |
| `closer-bullet`: a bullet's body → one closing tactic | 8 | 206 |

The most common `simp-args` edit drops `Option.getD_some` beside a
hypothesis `hv : τ.view = some _`. Simp closes that case on its own, so the
argument is used but redundant, which core's `linter.unusedSimpArgs`
doesn't flag.

## Checks

- **`lake build` passes,** with `warningAsError`. That includes
  `Statements.lean`, which restates every headline theorem and every
  typing rule, and `Axioms.lean`, which audits the main theorems' axioms.
- **No statement or definition changed.** `leanmin.py compare` over all
  4,918 constants reports 0 changed, 0 removed and 0 added. It lists 5
  lemmas Lean generated on demand for `grind`/`simp`: a matcher's
  congruence equations and `Decidable.decide.hcongr_2`.
- **No theorem gained an axiom.** Each edit was kept only if its axioms
  were a subset of the original's.

## Unreachable theorems: 35 removed

Of the 1,623 theorems, 118 aren't used by the roots' proof terms. The
roots are `Statements.lean`, `Examples.lean`, `Axioms.lean`, `Main.lean`,
the leaf result modules, and any name the markdown docs mention.

Two kinds of use leave no trace in a proof term:

- **An attribute.** A `@[simp]` lemma proved by `rfl` is used by `simp`
  through unfolding.
- **A tactic argument.** `simp only [foo]`, with `foo` such a lemma, names
  `foo` but the term doesn't.

Removing all 118 broke the build on exactly these: first `Ty.ftv_var`,
then `Scheme.toW_open`. So `dead --remove` keeps a theorem with an
attribute, and the analysis keeps a theorem named anywhere in the sources
outside its own declaration. That leaves 35 theorems, which were removed:

`CellV_scheme`, `Con.promFreeHead_ne_promise`, `Expr.sizeOf_pos`, `Pred.merge_instEq`, `Pred.toW_plus`, `Pred.tv_subst_of`, `PredEq.args_length`, `PredEq.four`, `Ret.rkeys_subst`, `Ret.subst_congr`, `Ret.tv_subst_nil`, `Sat.predEq`, `Scheme.mono_arity`, `Scheme.mono_preds`, `Scheme.rsub_invol`, `Subst.Within.rsubst_below`, `Ty.gen_bvs`, `Ty.rank_zero`, `Ty.subst_congr'`, `Ty.tv_subst`, `Ty.whnf_whnf`, `TyEq.mem_tv`, `TyEq.of_eq`, `TyEq.record_array`, `TyEqs.map_subst`, `Value.eq_of_isTag`, `checkEx_next`, `ctxRkeys_subst`, `ctxTv_subst_nil`, `eval_clock_agree`, `exists_four_of_map`, `letScheme_rest`, `objSlots_eq_F`, `objSlots_field_some`, `varBlock_subst_fresh`.

After the removal, `lake build` passes (2m41s), and `compare` against the
original snapshot finds these 35 removed and nothing else changed, added
or removed. The 83 others are kept: 29 carry an attribute, and 54 are
named in a proof.
