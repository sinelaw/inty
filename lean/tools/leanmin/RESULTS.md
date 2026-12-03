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
| `lake build`, elapsed | 2m54s | 2m46s |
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

## Not done: unreachable theorems

118 of the 1,623 theorems are used by none of the roots. The roots are
`Statements.lean`, `Examples.lean`, `Axioms.lean`, `Main.lean`, the leaf
result modules (AssignSub, LabelWeaken, MergeScheme, NoTimeout, PolyAnn,
Wire), and any name the markdown docs mention.

They are still in the source. Many are small `@[simp]` lemmas, like the
`Ty.rsub_number` family, or API lemmas kept for completeness. A `@[simp]`
lemma proved by `rfl` can be used by `dsimp` without appearing in any
proof term, so a few may in fact be needed. `leanmin.py dead --remove`
deletes them all, and `lake build` then shows which were used. The list:

- `Inty.Rigid` (30): `Ty.rsub_var`, `Con.rimg_maybe`, `Con.rimg_record`, `Ty.view_of_whnf_var`, `Ty.whnf_rsub_var`, `Ty.undefined_rsub`, `Scheme.rsub_arity`, `Ty.rsub_number`, `Ty.rsub_string`, `Ty.rsub_boolean`, `Ty.rsub_null`, `Ty.rsub_unknown`, `Ty.rsub_pre`, `Ty.rsub_abs`, `Ty.rsub_data`, `Ty.rsub_getter`, `Ty.rsub_proto`, `Ty.rsub_newTarget`, `Ty.rsub_absSlot`, `Ty.rsub_slot`, `Ty.rsub_array`, `Ty.rsub_promise`, `Ty.rsub_tuple`, `Ty.rsub_maybe`, `EntailsS.rsub`, `Ty.whnf_rsub_con`, `Ty.SlotOnVar.rsub`, `Pred.OnVar.rsub`, `HoldsOrVarW.rsub`, `RSubst.Off.mono`
- `Inty.InferComplete` (15): `Agree.scheme`, `Agree.mono`, `Sat.predEq`, `findIdx_getElem`, `letScheme_rest`, `exists_four_of_map`, `RTy.gen_bvs`, `Ty.gen_bvs`, `Agree.below`, `FnShaped.subst`, `TyEqs.map_subst`, `Ty.newTarget_subst`, `Ty.field_map_fn`, `objSlots_field_some`, `Ty.whnf_whnf`
- `Inty.RigidKeys` (10): `flatMap_congr'`, `RTy.rkeys_toPTy`, `Ty.rkeys_toRTy`, `Ty.rkeys_toPTy`, `RTy.rkeys_subst`, `Ty.rkeys_subst`, `PTy.rkeys_subst`, `Scheme.rkeys_subst`, `ctxRkeys_subst`, `Ret.rkeys_subst`
- `Inty.Infer` (7): `Ret.subst_none`, `Ret.subst_some`, `Ret.subst_congr`, `checkEx_none`, `exMode_none`, `Ex.mode_none`, `Ex.mode_some`
- `Inty.Soundness` (7): `CellV_scheme`, `Ty.strip_zero`, `Ty.rank_zero`, `VList.of_mem_zip`, `zip_zip_mem`, `mergeLabels_keys`, `TyEq.record_array`
- `Inty.TreeVars` (7): `Ty.tv_subst`, `TyEq.mem_tv`, `Pred.tv_subst_of`, `Scheme.tv_subst_tv`, `ctxTv_subst_nil`, `Ty.tv_subst_nil`, `Scheme.subst_congr_ftv`
- `Inty.Types` (7): `Ty.ftv_var`, `PTy.bvss_eq`, `PTy.bvs_app`, `PTy.bvs_mu`, `RTy.toPTy_bvs`, `Ty.toPTy_bvs`, `PTy.bvs_subst`
- `Inty.Wide` (6): `Scheme.toW_arity`, `Scheme.toW_mono`, `Pred.toW_plus`, `Scheme.toW_open`, `PPred.toW_cls_args`, `Scheme.Simple.toW`
- `Inty.Equi` (5): `TyEq.of_eq`, `Ty.whnf_var`, `PredEq.args`, `PredEq.four`, `PredEq.args_length`
- `Inty.InferInv` (5): `RTy.subst_congr'`, `Ty.subst_congr'`, `Subst.Within.single`, `Subst.Within.rsubst_below`, `Ty.Below.view`
- `Inty.Classes` (4): `objSlots_eq_F`, `Con.promFreeHead_ne_promise`, `Subst.find_mem`, `Subst.find_of_mem`
- `Inty.Rename` (3): `PTy.rsub_invol`, `PPred.rsub_invol`, `Scheme.rsub_invol`
- `Inty.TypeSubst` (3): `zip3_map`, `varBlock_subst_fresh`, `Ret.tv_subst_nil`
- `Inty.InferSound` (2): `Pred.merge_instEq`, `checkEx_next`
- `Inty.Subst` (2): `Scheme.subst_arity`, `Ctx.subst_empty`
- `Inty.Weaken` (2): `Scheme.mono_arity`, `Scheme.mono_preds`
- `Inty.Clock` (1): `eval_clock_agree`
- `Inty.Semantics` (1): `Value.eq_of_isTag`
- `Inty.Syntax` (1): `Expr.sizeOf_pos`
