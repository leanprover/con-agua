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
