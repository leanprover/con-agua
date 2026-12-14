# Lane d63-lookups: the lookup rejects (D63)

Lane of 2026-12-14 (Opus), follow-up of ronsync21 (`docs/design/ronsync21.md` §5, maintainer
ruling 2026-12-14). Branch `d63-lookups`, worktree `_tmp/wt/d63-lookups`.

Since con-leche #673/#674 (con-ron #216/#217, the twin at ec96f761) an undefined or rebound name,
level or expression index and an unknown quotient kind are `.invalid` (exit 1). L aborted there with
class `0` (exit 3): the table reads and tests were in the no-verdict closure (`nvFns`). The lane
makes L reject at the lookups that match a twin lookup one-to-one, in stages:

1. name and level lines (`apply_rec` and its callees);
2. expression lines (`apply_expr`, `expr_node`, the `node_*`, `ls_put`);
3. declaration lines (`decl_cv`, `lp_put`, the value; `decl_kind`'s unknown quotient kind);
4. inductive lines (`validateIndD`'s reads, in its order).

## 1. Stage 1: name and level lines

### Design

* **The getters take their reject code.** `tbl_get(i)`/`tbl_fresh(i)` (`IdTable.lean`) are generic
  in the reject `rj` they abort with: `name_get`/`level_get` with `R_UNDEFINED_NAME_INDEX`/
  `R_UNDEFINED_LEVEL_INDEX`, `name_fresh`/`level_fresh` with `R_NAME_INDEX_IS`/`R_LEVEL_INDEX_IS`.
  `i == TOMB` (an id past 18 digits, D2) stays class `0`. New class-`0` copies `name_get0`,
  `level_get0` (`rj = 0`) serve every read the twin does not make at that point; at this stage,
  every read outside the name and level lines (they move back to the rejecting getters in their
  stages, the inductive install path stays on them).
* **Unified models of the reads and tests** (`tblGetE`, `tblFreshE`), by hand: the generic
  `tblGetG`'s callee is a raw `⟪.call … fnd …⟫` splice, which `l_model` does not read. Their
  unified specs (`tblGetG_specE`, `tblFreshG_specE`) take the probe through `Triple.nv`. A reject is
  the twin's miss (`TblR.getE_rej`: `get? = none`; `TblR.freshE_rej`: `get?` is some).
* **Error claims only; the ok refinements stay the `Option` models'.** `apply_nstr`, `apply_nnum`,
  `apply_level`, `apply_str`, `apply_rec` get unified models (`l_model … unified nv`) and `RefC`
  claims whose ok half is `True`: a failure of class `≠ 0` is the twin's `parseNameEntryD`/
  `parseLevelEntryD` failing (`ErrClaim`). The ok refinements (`lineRecW_refines` and the
  `applyNStrW_refines` family, `StateDR.lean`) are untouched; `front_line` reads `apply_rec`
  through its run (`callE`), the ok half by the old spec, the error half by `RefC.run_err`.
  Converting the ok refinements to the unified models is a rewrite of `StateDR.lean`'s name and
  level proofs that this lane does not need.
* **The prelude's copies need nothing of their own.** `pre_apply_rec` and the rest call the shared
  getters, so they leave `nvFns` with the originals; the prelude's error claim is `front_run`'s on
  the prelude's bytes (`preFrontRun_errSim`, `builtinPrelude_ref`), so a reject there is the twin's
  reject of the prelude. (The ronsync21 plan had class-`0` getters for the copies; not needed.)

### Changes

* `IdTable.lean`: `tblGetG`/`tblFreshG` take `rj`; `tblBound`, `tblGetE`, `tblFreshE`, their
  unified specs (`tblGetG_specE`, `tblFreshG_specE`, the probe by `spFind_nv`), `tblGetE_ok`,
  `tblFreshE_ok`, `TblR.getE_rej`, `TblR.freshE_rej`.
* `Apply.lean`: `name_get`, `level_get` (`R_UNDEFINED_NAME_INDEX`, `R_UNDEFINED_LEVEL_INDEX`),
  `name_fresh`, `level_fresh` (`R_NAME_INDEX_IS`, `R_LEVEL_INDEX_IS`), `name_get0`, `level_get0`
  (class `0`), in `frontProg` and `FrontLookups`; `#guard`s for each reject code (`frontAbort`).
* The other callers move to the class-`0` copies: `ls_put`, `node_proj`, `node_const`, `expr_node`'s
  `sort` (`ApplyExpr.lean`), `lp_put`, `decl_cv` (`ApplyDecl.lean`), `vi_map_go`, `vi_ids_go`,
  `vi_all_go`, `vi_ctor`, `vi_rec`, `ind_cv`, `parse_rule_d` (`IndApply.lean`), and their proofs
  (the continuations `k_name_get` → `k_name_get0`: `IndApplyRefine2`, `IndApplyRefine7`,
  `FrontViE`; the guards and specs of `IndApplySpec`, `IndApplySpec2`). `expr_get`/`expr_fresh`
  stay class `0` (`rj = 0`) until stage 2.
* `ApplyRecRef.lean` (new): the unified specs of the four reads and tests, the unified models of
  `apply_nstr`, `apply_nnum`, `apply_level`, `apply_str`, `apply_rec` (generated; not `void`:
  `l_model` takes a unified callee only with a result), the twin's failures (`nameEntry_undef`,
  `nameEntry_rebound`, `levelEntry_rebound`, `levelEntry_read`: one per first failing lookup, in
  the twin's order) and the claims `applyNStr_ref`, `applyNNum_ref`, `applyLevel_ref`,
  `applyStr_ref` (the tables after `str_put_esc` by its frame), `applyRec_ref` (the record by
  `RecR`, as `lineRecW_refines`).
* `LineRef.lean`: `frontLineE` calls `apply_rec` by `callE_spec`; `frontLine_ref`'s name and level
  arm: an error is `applyRec_ref`'s claim through `RefC.run_err` (`LineClaim`'s placed disjunct,
  an `ErrClaim` is a `VerdictClaimR`), an ok run the old spec through `callW_of_callE`.
* Generated: the program, `nvFns` (out: `apply_nstr`, `apply_nnum`, `apply_level`, `apply_str`,
  `apply_rec`, `name_get`, `level_get`, `name_fresh`, `level_fresh`, `pre_apply_rec`,
  `pre_apply_str`; in: `name_get0`, `level_get0`), `checker.s`; `pins.bin` unchanged.
  `FrontProgAgree.frontFns` gains `name_get0`, `level_get0` (272 functions).
* Imports: `IdTable` publicly imports `L.ErrSpec`, so three modules drop theirs (`RecsTemp`,
  `NoVerdictClosed`, `DeclValE`; the shake gate).
* Fixtures (`tests/corners`, made from con-leche's `prop_proj.ndjson`, one line inserted before
  line 24): `name_index_undefined`, `name_num_pre_undefined`, `name_index_rebound`,
  `level_index_undefined`, `level_max_second_undefined`, `level_param_name_undefined`,
  `level_index_rebound`: con-ron ec96f761 exits 1 on each (its message names the index); master's
  checker 3; this branch 1 (`rejected: undefined name index …` and so on).

### Checks (stage 1)

* `scripts/gates.sh`: 17 OK (`links` after the deviations row and a moved anchor of
  `NoVerdictClosed.lean`, `overview-links.sh --update`; `shake` after the import changes above).
* `scripts/lake build ConAgua ConAguaAsm`: green, no warning, no `sorry`, no new axiom.
* `diff-e2e --refs` (con-leche 442df7ed's tests; con-ron ec96f761 from `_tmp/ref/con-ron-ec96`,
  `con-ron-lean-twin` rebuilt): 843/843 agree, kind differs 0, REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0; `rounds_forward_ref` still exits 3 (an expression line,
  stage 2). `tests/corners`: 16 agree, 1 INCOMPLETE (`natval_escaped_digits`, D60, as before).
* `Init` fixture `_tmp/fixtures/init/init435.ndjson` (`--jobs=1`, `instructions:u`, one run each,
  both accept): master 203.152739 G, stage 1 203.153334 G (+0.0003 %).

## 2. Stage 2: expression lines

### Design

As stage 1. `expr_get` rejects with `R_UNDEFINED_EXPR_INDEX`, `expr_fresh` with
`R_EXPRESSION_INDEX_IS`; the expression nodes read names and levels by the rejecting `name_get`,
`level_get` again; `expr_get0` (class `0`) serves the declaration and inductive lines until their
stages. `level_get0` has no reader left and is gone.

* **Two generic steps** (`ApplyExprRef.lean`): `read_ref` (a `tblGetE` read against the twin's
  read of the same index, `StateD.name`/`level`/`expr` as a `match` on the table: a reject is the
  twin's `.invalid`, an ok read continues with the twin's value) and `fresh_ref` (the same for
  `tblFreshE` against `freshName`/`freshLevel`/`freshExpr`). Each claim is a chain of them in the
  twin's order, then `refC_cls0` for the lifted interning (`liftK_cls0`).
* **`ls_put`'s loop** (`lsLoopE_ref`): by induction on the fuel, over `itemsN` (the twin's `us`):
  a reject at an item is `st.level` failing there, the earlier items read (`List.mapM_cons`); the
  pool writes keep the level table (`TblR.frame`) and the input.
* `front_line` reads `apply_expr` through its run, as `apply_rec`.

### Changes (stage 2)

* `ApplyExpr.lean`: `expr_get`, `expr_fresh` reject; `expr_get0` (class `0`) in `exprProg` and
  `ExprLookups`; `ls_put`, `node_proj`, `node_const` and `expr_node`'s `sort` read by `name_get`,
  `level_get` again. `ApplyDecl.lean` (`decl_cv`, the value), `IndApply.lean` (`vi_map_go`,
  `vi_ctor`, `ind_cv`, `parse_rule_d`) and their proofs (`ApplyDLineRef`, `IndApplySpec`,
  `IndApplySpec2`, `FrontViE`) move to `expr_get0`. `level_get0` is deleted.
* `ApplyExprRef.lean` (new): the unified specs of `expr_get`, `expr_fresh`; the unified models of
  `node_bin`, `node_let`, `node_proj`, `ls_put` (its loop `lsPutE.loop1`), `node_const`,
  `expr_node`, `apply_expr`; `read_ref`, `fresh_ref`, `liftK_cls0`; the claims `nodeBin_ref`,
  `nodeLet_ref`, `nodeProj_ref`, `lsLoopE_ref`, `lsPut_ref`, `nodeConst_ref`, `exprNode_ref`
  (by `ExprR`, against `exprOp`), `applyExpr_ref` (against `parseExprEntryD_eq`).
* `LineRef.lean`: `apply_expr` through `callE_spec`; the expression arm's error by
  `applyExpr_ref`.
* `TblR.getE_rej`/`freshE_rej` also give `i ≠ TOMB` (the index word is the record's id).
* `FrontRun.lean`: `frontAllProg_expr` gains the `expr_get0` field; `frontFns` gains `expr_get0`,
  loses `level_get0` (272).
* Fixtures (`tests/corners`): ten expression lines (`expr_*`), con-ron 1 on each, this branch 1.

### Checks (stage 2)

* `scripts/gates.sh`: 17 OK (after `ApplyExprRef`'s imports for `shake`).
* `diff-e2e --refs`: 843/843 agree, REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0;
  `rounds_forward_ref` exits 1 now (`rejected: undefined expr index …`), as con-leche expects.
  `tests/corners`: 26 agree, 1 INCOMPLETE (`natval_escaped_digits`, D60).
* `init435` (`--jobs=1`, `instructions:u`, one run, accept): 203.165556 G (master before the lane
  203.152739 G: +0.006 %).

## 3. Stage 3: declaration lines

### Design

* `decl_cv` reads by the rejecting `name_get`, `expr_get` and `lp_put` (its loop by `name_get`),
  in `parseCVD`'s order; `apply_decl`'s value read by `expr_get`. The install of an inductive
  block (`ind_cv`) needs `lp_put`'s loop with the class-`0` read until its stage: `lp_put0`
  (`lpLoop0`), the same model (`lpPutW`), so `ind_cv`'s proofs only change the spec's name
  (`lpPut0_spec`).
* **The unknown quotient kind**: `decl_kind` (`pl == 24`) rejects flag `0` with
  `R_UNKNOWN_QUOTIENT_KIND` (flag `5`, an escaped spelling, stays class `0`: D3). Its claim needs
  the scanner's converse, as the definitions' `safety` (`SafeLink`): `DeclQuotR` (`FrontE.lean`), a
  `quot` record whose kind con-leche reads as one of the four kinds does not get flag `0`;
  `QuotLink b` (`LineRef.lean`) on every declaration line, proved for every input by `quotLink`
  (`Verdict/FrontQuotE.lean`, a helper's: `strCode_kind`, `quot_loop'`, `quotEntry_link'`,
  `declLine_quot`, as `FrontSafeE.lean`'s). `FrontLineG`, `FrontRunG`, `ApplyDLineG`,
  `ApplyDeclG`, `DeclKindG` carry it beside `safe`; `frontRun_errClaim` proves it itself (no new
  argument for its three callers).
* `apply_decl` reads `decl_cv` through its run (`callE`, `declCv_ref` through `RefC.run_err`,
  `claimR_of_parseCVD`: `processLineCoreD` reads the common data first) and the value by its
  unified model (`valueFail_run`: a `safe` definition, a theorem, an opaque that is not `unsafe`,
  the common data read, then `getDeclD` fails; the tables after `decl_cv` by `cvW_frame`).
  `applyDecl_ref` takes `f.pl ≠ 25` (`apply_dline` calls it only there); `applyDecl_specE`,
  `applyDLine_specE`, `frontLine_specE` take `ExprLookups p` (for `exprGet_specE`).

### Changes (stage 3)

* `ApplyDecl.lean`: `lpLoop`/`declCv`/`applyDecl` read by the rejecting getters; `lpLoop0`,
  `lpPut0`, their specs; `decl_kind`'s quotient-kind reject; `DeclLookups.lp_put0`.
* `DeclCvRef.lean` (new): the unified models of `lp_put` (loop) and `decl_cv`; `lpLoopE_ref`,
  `lpPut_ref`, `declCv_ref`.
* `ApplyDLineRef.lean`: `quotUnknown_run`, the quotient-kind arm of `declKind_ref`,
  `claimR_of_parseCVD`, `cvW_frame`, `valueFail_run`, `applyDecl_ref` rewritten for the two new
  error sources.
* `FrontE.lean` (`DeclQuotR`), `LineRef.lean` (`QuotLink`), `Verdict/FrontQuotE.lean` (new).
* `IndApply.lean`: `ind_cv` calls `lp_put0`; `IndApplySpec2`: `lpPut0_spec`.
* Generated: `nvFns` (out: `decl_cv`, `lp_put`, `pre_decl_cv`, `pre_lp_put`; in: `lp_put0`,
  `pre_lp_put0`), the program, `checker.s`. `frontFns` gains `lp_put0` (273).
* Fixtures (`tests/corners`, `prop_proj.ndjson` with one declaration line appended): `decl_*`
  (name, type, universe parameter, three values, quotient kind), con-ron 1 on each, this branch 1.

### Checks (stage 3)

* `scripts/gates.sh`: 17 OK (after two imports for `shake`).
* `diff-e2e --refs`: 843/843 agree, REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0.
  `tests/corners`: 33 agree, 1 INCOMPLETE (`natval_escaped_digits`, D60).
* `init435` (`--jobs=1`, `instructions:u`, one run, accept): 203.165521 G (lane start
  203.152739 G: +0.006 %).

## 4. The install of an inductive block: the plan's premise does not hold

The ronsync21 plan (§5) kept the install path (`install_ind_d`, `inst_*`, `ind_cv`,
`parse_rule_d`) on class-`0` reads because "the twin's `installIndD` re-reads what `validateIndD`
read, which cannot fail after it". It reads more than that. `installIndD` (con-ron
`ExportC.lean`) calls `parseCVD` on every type, constructor and recursor record and `parseRuleD` on
every rule; `validateIndD` read only the types' and constructors' names and types, the `all`
lists, the listed constructors, the constructors' `induct`, and (not for a nested block) the
recursors' names. First reads at install, each `.invalid` on an unbound index in the twin:

* every record's universe parameter names (`levelParams.mapM StateD.name`);
* a recursor's type (`getDeclD`), and its name in a nested block;
* every rule's constructor name and right-hand side (`parseRuleD`).

L reads them by `name_get0`/`expr_get0`/`lp_put0` (class `0`: exit 3). Measured, con-ron ec96f761
against this branch, on `prop_proj.ndjson` with one index of its inductive line replaced by `999`
(`_tmp/d63/indfx/`): a type's universe parameter, a recursor's type, a rule's right-hand side, a
listed constructor (the last a `validateIndD` read, stage 4): con-ron 1, checker 3 on each.

Maintainer ruling (2026-12-14, "do as con-ron does"): option (a), prove the install's claims so
that every read that fails `.invalid` in the twin rejects in L; `name_get0`, `expr_get0` and
`lp_put0` go and D63 closes completely. With it: one model per function, as con-ron has one
extracted model per function (§5).

## 5. One model per function

Stages 1–3 had left functions with an `Option` model (the ok half, proved by the old
`*W_refines` theorems) beside the unified model (the error half). Each now has its unified model
only, and one refinement (`RefC`) whose ok fact carries what the `Option` refinement gave. Two
helpers did it, each in its own worktree:

* name, level and expression lines (`ApplyRecRef.lean`, `ApplyExprRef.lean`): `applyNStr_ref`,
  `applyNNum_ref`, `applyLevel_ref`, `applyStr_ref`, `applyRec_ref`; `nodeBin_ref`, `nodeLet_ref`,
  `nodeProj_ref`, `lsPut_ref`/`lsLoopE_ref`, `nodeConst_ref`, `exprNode_ref`, `applyExpr_ref`. The
  `Option` models (`applyNStrW` … `nodeW`, `lsLoopM`, `applyExprW`) and their `_dk` lemmas are
  deleted; a line's `DK` is a field of its post. A callee whose `Option` spec needs a fact about
  the caller's state (pool bounds, the input bytes) stays read through `callW_spec` and its spec
  applied in the proof (`intern_nstr`, `intern_ls`, `str_put_esc`, `node_lit*`, `num_end`,
  `read_nat`): listing it would add preconditions up to `front_line`.
* declaration lines (`DeclCvRef.lean`): `lpLoopE_ref`, `lpPut_ref` (post `LpPost`: the slice, the
  count, the frame, the handles, the twin's `mapM st.name`, the names bound, the input bytes
  kept), `declCv_ref` (post `DeclCvPost`, `parseCVD st cv = pure (cvpOf b m f)`); `declPush_grow`,
  `declPush_mode` (`ApplyDLineRef.lean`) on `DeclCvPost`. `cvW`, `declCvW` and their lemmas are
  deleted.

`frontLine_specE` reads `apply_rec` and `apply_expr` by their unified models (no `callE_spec`).

## 6. Stage 4: inductive lines

### Design

* **The validation** (`validate_ind_d`): `vi_map_go`, `vi_ids_go`, `vi_all_go`, `vi_ctor` and
  `vi_rec` read by `name_get`/`expr_get`. `vi_map(_go)`, `vi_ids_go` and `vi_listed(_go)` get
  unified models and one refinement each (`viMap_ref`, `viIdsGo_ref`, `viListed_ref`): the error
  half is the twin's `mapM` of its read failing from the current record on. The failure
  descriptions carry a read failure as one more first-failing check: `CtorFail` (the family's name,
  the constructor's type), `AllStop` (an `all` list's name, the record's own name), `RecFail` (the
  recursor's name). The twin-side lemmas (`validateIndD_orderFail`, `validateIndD_all`,
  `validateIndD_recsFail`) conclude `StopsV` (`FrontOrderE.lean`): the twin returns the record
  verdict, or fails in the monad with class `1`; `claimL_of_stops` turns either into the line's
  claim. The `mapM`s of the prefix fail at the read that misses (`validateIndD_tnErr`, `_ttErr`,
  `_lsErr`, `_cnErr`).
* **The install** (`install_ind_d`): `ind_cv` calls `decl_cv` (the declaration lines' common data:
  name, type, universe parameters, `parseCVD`'s order) and writes its four words; `parse_rule_d`
  reads by `name_get`/`expr_get`. Every install function has a unified model (`IndApplySpec2`:
  `cvE`, `ruleE`, `rulesGoE`, `rulesE`, `typeE`, `ctorRE`, `recRE`, `instTypesE`,
  `instCtorsE`, `instRecsE`, `installE`; `dind_alloc`, `ind_caps` and `decl_push` keep their word
  models) and one refinement (`cv_ref`, `rule_ref`, `rulesGo_ref`, `rules_ref`, `type_ref`,
  `ctorR_ref`, `recR_ref`, `instGo_ref`, `install_ref`): the ok half is what the `Option`
  refinement gave (`InstPost`, `InstallPost`, the latter with `DGrow`, so `installW_grow` goes),
  the error half `ErrClaim` of the twin's computation (`parseCVD`, `parseRuleD`, the `mapM`s,
  `installIndD`). `installIndD`'s recursor arm is `recT` once its `addWord`s are known not to
  overflow (`hRe`). `apply_ind` reads `install_ind_d` by its unified model; its failure is
  `processLineCoreD`'s after `validateIndD` accepted.
* `decl_cv`'s refinement takes `LkR` (the tables and `DLP`'s size and top, moved to
  `DeclCvRef.lean`) instead of `StateDR`, so the install's pool writes below the top do not lose
  it; `LpPost` gains `bound` (the names read are bound) and `bytes` (the input bytes kept), `PExt`
  `bytes`: `decl_cv` needs the input bytes at every record.
* `name_get0`, `expr_get0`, `lp_put0` (with `lpLoop0`, `lpLoopM`, `lpPutW`, `lpLoopM_facts`)
  are deleted; nothing reads a table with a class-`0` miss any more. D63 moves to Fixed.

### Changes (stage 4)

* `IndApply.lean`: the rejecting reads; `ind_cv` by `decl_cv`.
* `IndApplySpec.lean`, `IndApplySpec2.lean`: the unified models; `IndApplyRefine2/3/7/9.lean`,
  `Verdict/FrontViE.lean`, `FrontOrderE.lean`, `FrontRecsE.lean`: the validation's refinements and
  twin lemmas; `IndInstallRefine{,2,3,4,5}.lean`: the install's; `FrontPreOK2.lean`:
  `applyInd_specE`, `applyInd_ref`.
* `apply_ind`'s, `apply_dline`'s and `front_line`'s specs take `IndApplyLookups` and
  `IndInstallLookups`; `declPush_grow`/`declPush_mode` moved to `ApplyDLineRef.lean` (an import
  cycle through `FrontPreOK1`).
* `nvFns` (1765 names), `frontFns` (270), the program, `checker.s` regenerated.
* Fixtures (`tests/corners`, `prop_proj.ndjson` with one index of its inductive line unbound): 14
  `ind_*`, every read of `validateIndD` and `installIndD`; con-ron 1 and this branch 1 on each.

### Checks (stage 4)

* `scripts/gates.sh`: 17 OK (after the `shake` imports).
* `diff-e2e --refs` (con-ron ec96f761): 843/843 agree, REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0.
  `tests/corners`: 47 agree (the 14 `ind_*` among them), 1 INCOMPLETE (`natval_escaped_digits`,
  D60).
* `init435` (`--jobs=1`, `instructions:u`, one run, accept): 203.165571 G (stage 3 203.165521 G;
  lane start 203.152739 G: +0.006 %).
