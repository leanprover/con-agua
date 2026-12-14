# Lane ronsync20: the con-ron sync 7f99e241 → fabfc09b

Lane of 2026-12-14 (Opus), con-ron `7f99e241 → fabfc09b` (16 commits: con-ron tasks 214, 215),
con-leche `1982aee7 → 310a937f` (5 commits: con-leche tasks 670, 671, 672). Branch `ronsync20`,
worktree `_tmp/wt/ronsync20`; one helper (`ronsync20-fold`, the fold's proof:
`docs/design/ronsync20-fold.md`). Neither revision was on GitHub when the lane ran.

## 0. Footprint

`_tmp/bump-fabfc09b/report.{txt,md,json}`. con-ron: definitions 7 changed, 12 new; types 1 new
(`FoldSpec`); theorems 11 changed, 31 new. con-leche: definitions 5 changed, 8 new. L items to
re-check: **13** (13 citations changed, 9 through a changed helper); declarations of ours affected:
68 (48 theorems) in 24 files (the `FoldAt` hits are a name collision with our `L.Checker.FoldAt`).
Changed twin definitions nothing of ours cited: 23 (17 new: the fold, `dropArgs`,
`iotaValsAt`). `pins/` and con-leche's test expectations did not move (net of #671 and its revert
#672). Toolchain unchanged (v4.36.0).

**The bump.** As in ronsync14–16: the first run failed in `lake update` on the unpushed con-leche
310a937f; `git fetch --refetch ~/p/con-leche 310a937f…` into the worktree's private
`.lake/packages/con-leche`, `lakefile.toml` reset, the bump again (con-ron fabfc09b came from the
local checkout through the reference clone). Then the lakefile and manifest name con-ron by its
GitHub URL at fabfc09b (con-leche 310a937f through con-ron's manifest), the private package
checkout's `origin` set to that URL; `--check` ok. **con-ron fabfc09b and con-leche 310a937f must
be pushed** before the main tree's `.lake/packages` can follow (PLAN.md, step 5). Markers after
the bump: 22 lines in 6 files. Build after the bump: `KnotMono1` (the store-growth lemmas of the
changed ι functions) and `WhnfCore` (`IotaRecAtOK`).

## 1. What changed upstream

* **con-leche task #670 / con-ron task #214** (executed): every induction hypothesis of a rule
  body is the recursor at its own prefix, `r.{us} #p₁ … #p_rP …`; the rule-body memo now holds the
  body with each such prefix node folded into one variable bound outside the prefix
  (`foldPrefixFast`, a memoized DAG walk sharing `liftLooseBVars`' memo `liftC`), and the ι step
  substitutes the redex's own prefix node there (`dropArgs (ne - rP) e`, `iotaValsAt`), so the
  hypotheses reuse the redex's node instead of rebuilding it. On a prefix node with a loose bound
  variable the step instantiates the rule's own body, unmemoized (`lamBody`, `instLPFast`,
  `iotaVals`). The ι step takes the redex spine `e` and its argument count `ne`
  (`iotaRecAt … e ne sargs`); `whnfAppIota` takes the node `whnfApp` built (`node`),
  `iotaRecSpine` and `whnfStuck` pass their spine.
* **con-leche task #671 / con-ron task #214**: a `PUnit` type pin and a sixth pin variant
  (lean4#17118); **reverted** by con-leche task #672 / con-ron task #215 (lean4 withdrew the
  change). Net: nothing; the pin variants stay at five (`PIN_VARIANTS` unchanged), `pins.bin`
  unchanged.

## 2. The port

* **The fold** (`Arena/FoldL.lean`, new): `prefix_node_b(r, us, m, k, e)` (the twin's
  `prefixNodeB`, a loop down the spine; a dangling handle aborts through `expr_view_ok`), `fold_go`
  and its arms `fold_app/lam/forall/let/proj` (`lift_go`'s shape at cursor `k`, the memo `lfSch`;
  the `app` arm tests the node itself first and folds a prefix node to `intern_bvar(k + rP)`, an
  abort where the word wraps, the twin's `addWord`), `fold_entry(r, us, rP, h, k, f)` (the walk
  between two `lf_clear`s, the handle masked to 32 bits as `inst_entry`'s). Its proof is the
  helper's (`Arena/Fold.lean`, `Arena/FoldRefine.lean`, `Arena/ExprViewOk.lean`, the `CoreS`
  bridge in `CoreWalks.lean`): the stub `FoldPrefixOK` (`IotaCallees.foldPrefix`) takes `HW r`
  and `HW us` (L compares the words with the 32-bit `const` fields, the twin the handles; the
  neighbouring stubs take `HW` of every handle, and `rule_body_at` has both).
* **`drop_args(k, e)`** (`WhnfIota.lean`): the twin's `dropArgs`, `lam_body`'s loop over `app`
  nodes; `daW_ok`/`callW_dropArgs` (`WhnfIotaRefine.lean`), read-only.
* **`rule_body_at(rec, ctor, po, pl, rhs, rP, nf, us)`**: `lam_body(rP + nf)` (the binder-count
  capacity abort moved here from `iota_rec_fire2`), `inst_lp`, then `fold_entry(rec, us, rP, b,
  nf, 4·10⁹)`, memoized as before; `ruleBodyAt_refines'` takes `FoldPrefixOK`.
* **The ι chain** threads the spine: `iota_rec_at`, `iota_rec_major`, `iota_rec_fire` take
  `(e, ne)`; `iota_rec_fire2` computes the prefix node (`drop_args((ne - rP) · [rP ≤ ne], e)`),
  tests it (`loose_bvars_bounded_fast(4·10⁹, 0, pn)`) and either pushes it on the stack below the
  two copied ranges and substitutes into the folded body (`iotaValsAt`) or runs the old path on the
  rule's own body (`lam_body`, `inst_lp`, `iotaVals`). `whnf_app_iota(mode, vis, d, node, hd, vo,
  vn)`; `whnf_app` passes `ap`, `whnf_stuck` its `e` and argument count, `iota_rec_spine` its `e`.
  Proofs: the twin's decomposition gains `iotaRecReductT` (`WhnfIotaRecRefine.lean`);
  `fire2_ref` splits on the closedness test (`RefE.split`), the push by `push1_ok`, the values by
  `iotaValsAt_eq`; every statement from `IotaRecAtOK` down takes `e ne` and `HW e`;
  `appIota_ref`, `stuck_ref`, `irs_ref`, `appIota_at`, the verdict halves (`IotaRecAtE`,
  `IotaRecFireE`) follow. `KnotMono1` derives the store-growth lemmas of `liftGet/Set/Clear`,
  `addWord`, `prefixNodeB`, `foldPrefixGo`, `foldPrefixFast`, `dropArgs`.
* **Generated data**: the program (2139 functions, 0 stubs), the call closures (`core_fns` …
  `nv_fns`), `checker.s`; `pins.bin` unchanged. The hand-kept closure lists gained the fold's
  functions and `drop_args` where `rule_body_at` is in them (`imFns`, `cdFns`, `kdFns`, the arm
  lists of `IndArmFns`), and `lf_*` where the lists lacked them; the whole-program kernel checks
  `import all ConAgua.Arena.FoldL` (its `FunDecl`s are `@[no_expose]`). `iotaKeptFns` lists
  `drop_args` and `loose_bvars_bounded_fast`.

## 3. Deviations

None new. The fold's aborts (`k + 1` or `k + rP` wrapping a word) are capacity aborts as
`lift_go`'s.

## 4. Checks (final tree)

* `scripts/gates.sh --all` (`CON_RON` the fabfc09b build): 17 OK (`links` after re-pointing
  `checkerProg_nv`'s anchor in OVERVIEW.md and `overview-links.sh --update`; `shake` after deleting
  six imports of the fold's modules the build does not need). `provenance.py check --strict`:
  1820 citations, all exact at con-ron fabfc09b, con-leche 310a937f; no marker left (22 after the
  bump). `asm_file.py --check` current; `pins.bin` unchanged.
* `scripts/lake build ConAgua ConAguaAsm @con-ron/ConRonBridge`: green, no warning, no `sorry`,
  no new axiom.
* `diff-e2e --refs` (con-leche 310a937f's tests; con-ron fabfc09b built in `_tmp/ref/con-ron-fabf`):
  843/843 agree (477 accepted, 366 not), REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0.
  `tests/corners`: 9 agree, 1 INCOMPLETE (`natval_escaped_digits`, D60, as before).
* Census: 1710/1726 targets proven (15 n/a, `maxNatSizeDefault` todo as before), 0 sorry, e2e
  cone 100.0 %.
* `Init` fixture `_tmp/fixtures/init/init435.ndjson` (`--jobs=1`, `instructions:u`, one run each,
  both accept): master 204.314 G, this branch 203.120 G (−0.58 %; con-ron measured −0.52 % on
  `Init`).

## 5. Open points

* After landing: `lake env true` in the main tree (once con-ron fabfc09b and con-leche 310a937f
  are pushed), the shared-cache refresh, the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-fabf`; PLAN.md
  step 5).
