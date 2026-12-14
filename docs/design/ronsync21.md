# Lane ronsync21: the con-ron sync fabfc09b → ec96f761

Lane of 2026-12-14 (Opus), con-ron `fabfc09b → ec96f761` (16 commits: con-ron tasks 216, 217),
con-leche `310a937f → 442df7ed` (2 commits: con-leche tasks 673, 674). Branch `ronsync21`, worktree
`_tmp/wt/ronsync21`; no helpers. Neither revision was on GitHub when the lane ran.

## 0. Footprint

The lane started at con-ron 8659440d (task #216, con-leche #673 only) and was re-pinned to ec96f761
(task #217, con-leche #674) by ruling mid-lane.

* `_tmp/bump-8659440d/report.{txt,md,json}` (fabfc09b → 8659440d): con-ron definitions 10 changed,
  theorems 2 changed; con-leche definitions 5 changed. L items to re-check: **18** (the table reads
  and fresh tests `nameGet` … `exprFresh`, the `processLineCoreD` citers `lpPut`, `declKind`,
  `declPush`, `declCv`, `applyDecl`, `applyInd`, `applyIndLine`, the `applyLine` citers `frontLine`,
  `applyDLine`, `applyRec`, `applyStr`, and `frontRun` through `scanErrToError`); declarations of
  ours affected: 38 (18 theorems) in 17 files.
* `_tmp/bump-ec96f761/report.*` (8659440d → ec96f761): one definition each side
  (`scanErrToError`, `ScanErr.toError`); L items: 1 (`frontRun`).
* `pins/` did not move; con-leche's test expectations did (twelve fixtures 3 → 1, #673). Toolchain
  unchanged (v4.36.0). Markers after the bumps: 22 + 1; none left.

**The bump.** As in ronsync20: `lake update` failed on the unpushed con-leche; `git fetch --refetch
~/p/con-leche <rev>` into the worktree's private `.lake/packages/con-leche`, `lakefile.toml` reset,
the bump again (con-ron from the local checkout). Then the lakefile and manifest name con-ron by its
GitHub URL at ec96f761 (con-leche 442df7ed through con-ron's manifest), the private package
checkout's `origin` set to that URL; `--check` ok. **con-ron ec96f761 and con-leche 442df7ed must be
pushed** before the main tree's `.lake/packages` can follow (PLAN.md, step 5).

## 1. What changed upstream

* **con-leche task #673 / con-ron task #216** (maintainer ruling 2026-12-14): a JSON export that is
  not in its format is a reject (`.invalid`, exit 1), no longer an error (exit 3). `ScanErr.toError`
  makes every scanner tag but `noProgress` `.invalid`; `applyLine`'s failures (undefined or rebound
  name/level/expression index, unknown quotient kind, a misplaced line) are `.invalid`. Twelve e2e
  verdicts move 3 → 1.
* **con-leche task #674 / con-ron task #217**: `noProgress` too. `scanLineFwd_err_iff` says the
  scanner fails, with any tag, exactly on the lines the specification does not have, so every scan
  failure is `.invalid` (`scanErrToError e = .invalid …`). `feedChunk`'s own progress guard (a line
  that scans to a position at or before its start) stays `.internal`. No verdict changes.

## 2. The port

* **Every scan failure is a reject.** `front_run`'s loop aborts with the new reason `R_A_LINE_NOT`
  ("a line not in the export format", L's own message: the twin renders the scanner's error) where
  `front_line` answers `(0, 0)`; the three value codes keep their reasons (D59). `nx <= i` still
  returns the line number (`ok N`, exit 3): `feedChunk`'s progress guard. Proof: `FrontLinePost`'s
  `(0, 0)` and `(2, c)` arms now carry "con-leche's scan fails" (`scan_err_of_fwd`: a validator
  answer `(0, _)` is a failure, from `lineFwd_link`), and `finishFrom_scanErr` gives the twin's
  reject, through `feedChunk` with a newline after the line, else through `applyFinalLine` on the
  tail in place or from a copy; `twinCls (scanErrToError e) = 1` is `rfl`.
* **D62 fixed.** con-leche's `scanLineFwd_spec` determines the failures by the line's bytes as well
  as the successes, so the copy the streaming driver scans fails exactly when the line in place
  does (`ChunkBridge.scanLineFwd_extract_err`, 15 lines, no new import). `front_line` no longer asks
  `newline_from`: the L function, its model `newlineFromN`, its specs and its link `newlineFrom_iff`
  are deleted (dead code). `tests/corners`' `last_line_bad_string_no_newline` now exits 1.
* **A misplaced line is a reject** (`R_A_META_LINE`, `R_THE_FIRST_LINE`, the twin's
  `lineRecMisplaced`). `front_line` tests the header and the name, level and expression lines; a
  declaration line (`pl = 0`) is tested in `apply_dline(j, first)` after `rec_decl_line`, where the
  record is known to be a declaration (in `front_line`, `pl = 0` does not exclude the header).
  `LineClaim` and `applyDLine_ref`'s claim gain the misplaced disjunct, `ApplyDLinePost` the
  `first = 0` field; `recR_misplaced`, `finishFrom_misplaced` are new.
* **Reasons**: ten rows (the twin's undefined/rebound/quotient-kind messages, the two placement
  messages, `R_A_LINE_NOT`); `scripts/reasons.py` reads `reboundError "name" i` as the message
  `name index … is already bound` (its `--add` had taken the bare argument strings for messages).
* **Generated data**: the program (2137 functions, 0 stubs), the closures, `checker.s`; `pins.bin`
  unchanged. `Makefile`'s smoke test expects exit 1 for `not json`; `main.c`'s comment and
  OVERVIEW's exit table follow (`ok 1` is the progress guard).

## 3. Deviations

* **D63 (new, Temporary, maintainer ruling 2026-12-14)**: an undefined or rebound name, level or
  expression index and an unknown quotient kind still abort with class `0` (exit 3) where the twin
  rejects: completeness only; fixture `rounds_forward_ref`. §5 is the follow-up lane.
* **D62 fixed** (above).

## 4. Checks (final tree)

* `scripts/gates.sh --all` (`CON_RON` the ec96f761 build in `_tmp/ref/con-ron-ec96`): 17 OK
  (`links` after OVERVIEW's exit table and `overview-links.sh --update`). `provenance.py check
  --strict`: 1819 citations, all exact at con-ron ec96f761, con-leche 442df7ed; no marker left.
  `bump-con-ron.sh --check` ok; `reasons.py --check` ok.
* `scripts/lake build ConAgua ConAguaAsm @con-ron/ConRonBridge`: green, no warning, no `sorry`, no
  new axiom.
* `diff-e2e --refs` (con-leche 442df7ed's tests; con-ron ec96f761, `con-ron-lean-twin` rebuilt):
  843/843 agree (477 accepted, 366 not), kind differs 0, REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0. Of #673's twelve fixtures, eleven exit 1 as con-ron
  (`rejected: a line not in the export format`, `… a meta line after the first line`, `… the first
  line is not the meta header`); `rounds_forward_ref` exits 3 (D63). `tests/corners`: 9 agree,
  1 INCOMPLETE (`natval_escaped_digits`, D60, as before).
* Census: 1710/1726 targets proven (as before), 0 sorry, e2e cone 100.0 %.
* `Init` fixture `_tmp/fixtures/init/init435.ndjson` (`--jobs=1`, `instructions:u`, one run each,
  both accept): master 203.120 G, this branch 203.153 G (+0.016 %).

## 5. Follow-up lane: the lookup rejects (D63)

**Why it is not a sync step.** `name_get`, `level_get`, `expr_get` and `name_fresh`, `level_fresh`,
`expr_fresh` (`tblGetG`/`tblFreshG`, `Front/IdTable.lean`) are in the no-verdict closure (`nvFns`):
the generated models of every caller (`unified nv`) read their failures as class `0`. A reject in
them takes 52 functions out of the closure (query over `checkerProg`): `apply_rec`, `apply_str`,
`apply_nstr`, `apply_nnum`, `apply_level`; `apply_expr`, `expr_node`, `node_bin`/`node_const`/
`node_let`/`node_proj`, `ls_put`; `decl_cv`, `lp_put`; the inductive path (`ind_cv`, `ind_type`,
`ind_ctor`, `ind_rec`, `ind_rules(_go)`, `parse_rule_d`, `install_ind_d`, `inst_types`/`inst_ctors`/
`inst_recs`, `vi_ids_go`, `vi_listed(_go)`, `vi_map(_go)`) and the `pre_` copies the prelude runs.
Each needs a model that carries its error and a claim that the twin fails `.invalid` at the same
point with nothing of another class first; `apply_rec`/`apply_expr` have success-only refinements
today (`lineRecW_refines`, `applyExprW_refines`).

**The plan: reject only where a twin lookup matches one-to-one.**
1. Split the getters: `name_get`/`level_get`/`expr_get`/`*_fresh` reject (`R_UNDEFINED_*`,
   `R_*_INDEX_IS`; `i == TOMB` stays class `0`: the twin can succeed there, D2) and new class-`0`
   twins (`*_get0`) for every site the twin does not look up at that point: the install path
   (`install_ind_d`, `inst_*`: the twin's `installIndD` re-reads what `validateIndD` read, which
   cannot fail after it), the prelude's `pre_` copies (fixed data), and any lookup L makes for its
   own layout. Only the matching sites leave `nvFns`.
2. Name and level lines first (`apply_rec` and its three callees): the twin's order is fresh test,
   then reads; L's `R_LONG_NUMBER` decline before them is D2's. Then expression lines (`apply_expr`,
   `expr_node`, the `node_*`; the `const` level list in `ls_put`); `rounds_forward_ref` closes here.
   Then declaration lines (`decl_cv`: `parseCVD`'s name, level parameters, type, before every
   decline of `processLineCoreD`; the value read after), and `decl_kind`'s unknown quotient kind
   (`R_UNKNOWN_QUOTIENT_KIND`). Inductive lines last: `validateIndD` interleaves its reads with
   record verdicts (`vi_*` already carry verdict claims), so each read keeps its order there.
3. For each, an error-carrying unified model (`l_model … unified`) and a `RefC` whose claim is
   `VerdictClaimR` of the twin's step; `frontLine_ref`'s name/level/expression arms then read
   `apply_rec`/`apply_expr` through `RefC.run_err` as the declaration arm reads `apply_dline`.
4. Fixtures: one per kind (undefined name/level/expression index, rebound of each, unknown quotient
   kind), in `tests/corners` until con-leche has them.

## 6. Open points

* After landing: `lake env true` in the main tree (once con-ron ec96f761 and con-leche 442df7ed are
  pushed), the shared-cache refresh, the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-ec96`; PLAN.md
  step 5).
* D63's lane (§5).
