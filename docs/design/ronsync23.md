# Lane ronsync23: the con-ron sync f902c776 → 91712d9d, the complete level comparison

Lane of 2026-12-16 (Opus), con-ron `f902c776 → 91712d9d` (12 commits: con-ron task #219),
con-leche `0516f9bb → 65745f48` (7 commits: con-leche task #677). Branch `ronsync23`, worktree
`_tmp/wt/ronsync23`; two short-lived helpers (forks, same worktree, disjoint files). Neither
revision was on GitHub when the lane ran: the lakefile and the manifest name con-ron by its GitHub
URL at 91712d9d, the package clones were fetched from the local checkouts.

## 0. Footprint

`_tmp/bump-91712d9d/report.{txt,md,json}`: con-ron definitions 26 changed, 1 removed
(`liftFueled`); con-leche definitions 39 changed, 8 new (the guarded normal form), 8 removed
(`combining`, `simplify`, `leqCore`, `rest`, `imaxRules`, `byCases`, `defaultFuel`,
`liftFueled`). L items to re-check: **87** (75 citations changed, 14 gone, 2 through a changed
helper); declarations of ours affected: 345 (197 theorems) in 109 files. `pins/` unchanged; the
test expectations moved (the five level fixtures below). Toolchain unchanged (v4.37.0).

## 1. What changed upstream

con-leche #677: universe-level comparison is complete and total. `Level.leq`, `isEquiv` and
`isEquivList` answer `Bool` through the guarded normal form (`normAux` with the linear
`imax u (imax v w) = imax (max u v) w` rule, `Guarded.le`, `normLe`); the simplifier, the fueled
`leqCore` cascade, `defaultFuel`, `liftFueled` and the level decline are gone. con-ron #219 ports
it: `lvlEq?`/`lvlsEq? : AM Bool`, every `liftFueled` site drops its decline, the verdict caches
hold `Bool`.

## 2. The port

**The level algorithm** (`Arena/LevelNorm.lean`, new; `LevelNormRel.lean`, new). The normal form
lives on the level scratch heap in three-word cells (`lh_mk`): a guard is a chain `[x, next, 0]`,
a piece list a chain `[piece, guard, next]` with the piece `[0, 0, k]` (`const`) or `[1, x, k]`
(`var`); `0` is the empty list. The lists are in con-leche's order (a front cell is a cons), so
the refinements are against con-leche's text directly (con-ron reverses them into `Vec`s;
deviation row D64, representation only). Functions: `lg_has` (`contains`), `lg_sub`
(`subsetNames`), `lg_sub_cons` (`subsetNames h (x :: g)` without building the cell, as con-ron's
`subset_names_cons_from`), `lg_add_guard`, `lg_add_const`, `lv_norm` (`normAux`; the `imax` rules
build their levels on the heap, as the twin), `pc_le` (`Guarded.le`), `pc_any`, `pc_all`
(`normLe`). `lv_norm` aborts (class 0, a capacity check) before the offset would pass `2^62`, so
`m + 1` in `pc_le` cannot wrap. The decoders `GdR`, `PcR`, `PsR` (inductive, over `Cell`, a
non-empty `lvNodeW` view) carry over heap growth (`HeapExt`); `normW_ok` is by induction on the L
fuel, one case per constructor of the argument's `LvR` derivation (and of the right side's for
`imax`).

**The entries** (`LevelEquiv.lean`, `LevelEquivRel.lean`): `lv_leq_top`, `lv_equiv`, `lv_equivs`
answer `1`/`0` (`b2w`): structural equality (`lv_eq`), then both normal forms, then `pc_all`
(both ways for `isEquiv`). Deleted: `lv_comb`, `lv_simp`, `lv_subst` (one key), `lv_subsimp`,
`lv_dist1`, `lv_dist2`, `lv_leq`, `lv_rest`, `lv_imax`, `lv_imax_l`, `lv_imax_r`, `lv_cases`,
`lv_cases_at`, the files `LevelLeq`, `LevelLeqRel`, `LevelLeqSpec`, `LevelSubst` (its `subK₂` and
`succK` moved to `LevelSubstL`), and `encO`/`decO`/`DR`. `LevelSimp`/`LevelSimpRel` are
`LevelNz`/`LevelNzRel` (`isNeverZero` only; the allocation lemmas `mk_succ`/`mk_max`/`mk_imax`
are in `LevelHeapRel`).

**The caches and the callers.** `lvl_eq_c`/`lvls_eq_c` (`CoreLevels.lean`) answer the verdict
word `1`/`0` and record every miss (the `none` arm is gone); their refinements decode by `decB`.
`lvl_eq_true` and `lvl_eq_fueled` are gone (both were `lvl_eq_c` now); every caller mirrors the
twin's site without `liftFueled`: `quick_sort`, `spine_cmp`, `struct_eta_cert_tail`,
`stuck_rest`, `is_prop_type`, `proof_irrel_half` (still `0`/`1`/`2`: no sort, a sort, `Prop`),
`iota_rec_vck`, `target_class_match`, `target_major_of_outside_tail`, `check_field_sort_bound`,
`check_block_agree_one`, `check_block_positivity_init`, `nest_inst_type_ty`, `block_shape_with_sort`,
`block_shape_tail`, `check_thm_val`, `expr_lvl_eq`. `IndStubs.decLvlEq` reads a `Bool`;
`Verdict/LefRef.lean` is `Verdict/LvlEqRef.lean` (`RefE.bindLvlEq`, `RefE.bindLvlEqE` for a
`lvl_eq_c` call outside the verdict closure); `IndInstallSpec/LvlEqFueledSpecC.lean` is
`AgreeBodyAM.lean`. The twin texts restated in our proofs (`quickPairT`, `spineCmpT`,
`setTailT`, `piHalfT`/`piHalfA`, `iotaRecVckT`, `sfbT`, `agreeBodyAM`, …) follow the twin.

**Generated data**: the program (2131 functions, 0 stubs; 15 gone, 9 new) and the call closures,
the hand-kept function lists that name level functions, `checker.s`.

**Gates' fallout**: seven imports the sync left unused (shake), one of them needed after all and
allowlisted (`PosE1M` → `LvlEqRef`); the link expectations (moved lines, OVERVIEW anchors
repointed). Hand-written proofs and code: about +2 580 / −3 370 lines (`Arena`, `Verdict`,
`Front`); generated `Checker` files ±1 860.

## 3. Checks (final tree)

* `scripts/gates.sh --all` (`CON_RON` the 91712d9d build in `_tmp/ref/con-ron-9171`): 17 OK
  (the build from this worktree's own `.lake`, every touched module elaborated here; `warnings`
  clean). `provenance.py check --strict`: 1811 citations, all exact at con-ron 91712d9d, con-leche
  65745f48; no marker left. `bump-con-ron.sh --check` ok. `asm_file.py --check` ok (both parsers
  agree, 273 053 directives; `pins.bin` unchanged). `make check` ok. No `sorry`, the axiom guards
  unchanged.
* `diff-e2e --refs` (con-leche 65745f48's tests): 845/845 agree (482 accepted, 363 not), REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0. `tests/corners`: 47 agree, 1 INCOMPLETE
  (`natval_escaped_digits`, D60, as before).
* **Verdict changes**: `level_fuel_const`, `level_fuel_sort`, `level_fuel_mutual` 2 → 0 (master's
  binary declines them), `level_complete_equiv`, `level_complete_leq` 1 → 0 (master rejects them),
  as con-leche and con-ron.
* Census: 1707/1723 targets proven (as master), 0 sorry, e2e cone 100.0 %.
* `Init` (con-ron's export `_tmp/corpus/init.ndjson`, 61 002 declarations; `instructions:u`, one
  run each, both accept): master 220 854 536 167, this branch 220 771 226 246 (−0.04 %).

## 4. Open points

* Push con-ron 91712d9d and con-leche 65745f48, then PLAN.md step 5: `lake env true` in the main
  tree, the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-9171`).
