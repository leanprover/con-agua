# Lane ronsync19: the con-ron sync 3824c0c8 → 7f99e241

Lane of 2026-12-12 (Opus), con-ron `3824c0c8 → 7f99e241` (11 commits: con-ron task 213),
con-leche `ae06c0a0 → 1982aee7` (6 commits: con-leche tasks 668, 669). Branch `ronsync19`,
worktree `_tmp/wt/ronsync19`; no helpers. Both revisions were on GitHub before the bump.

## 0. Footprint

`_tmp/bump-7f99e241/report.{txt,md,json}`. con-ron: definitions 72 changed, 46 removed; types 1
removed (`CanonMapD`); theorems 22 changed, 4 new, 55 removed. con-leche: definitions 5 changed, 29
removed. L items to re-check: **40** (15 citations changed, 23 gone, 3 through a changed helper);
declarations of ours affected: 315 (268 theorems) in 84 files. `pins/` moved (the nightly-2026-12-12
variant; the prelude without `And`); the test expectations moved (`iff_rec_opaque` 1 → 0, the new
`prop_eta_rec_opaque` 0, the `corner_andpin_*` and `and_rec_opaque_noand` fixtures removed).
Toolchain unchanged (v4.36.0).

**The bump.** `bump-con-ron.sh 7f99e241`: lakefile and manifest name con-ron on GitHub, `--check`
ok. Build after the bump: `AndPinScratch`, `DeclTwin`, `KnotMono1`, `Pins`, `StoreDenIntern` (and
the `DeclCanon*` chain, whose import `ConRon.Arena.Canon` is gone).

## 1. What changed upstream

* **con-leche task #669 / con-ron task #213** (executed): a recursor's major premise gets structure
  η at every instance of an η family, a proposition included (official's
  `to_cnstr_when_structure`: the `hasEta` flag alone decides). The never-zero test of the η rescue,
  the name-keyed `And` rescue, the fold's `And` pin (`andPinOk` in `recordCheck`), the pinned `And`
  block and names, and the level-parameter canonical form only the pin used are gone; the pin table
  has 63 slots; the prelude is the four basis blocks and `Bool` (5 records).
* **con-leche task #668**: the pin variant of nightly-2026-12-12 (lean4#17112, `Nat.IsValidChar`),
  first in `natOpPinSets` (five variants).

## 2. The port

* **The rescue** (`WhnfIota`, `WhnfM2C`): `m2c_arms` returns the major when `eta_rescue_table`
  answers `0` (`m2c_and`, `m2c_and2`, `and_rescue_slots` go); `m2c_eta2(d, T, ec, ef, to, tn, ust,
  major)` fabricates without `family_never_zero_at` (gone; `former_never_zero_at` stays for ι case 3);
  `eta_rescue_table` reads no pin. Proofs: `etaRescueTable?` is an `Option` (`ert_ok` an equation,
  `m2c_arms` passes `eta_rescue_table` by `RefE.onlySim`); `m2cEta2_ref` loses the never-zero step;
  `M2CProg'` and the `m2c` chain lose the `ProjCallees`/`PropReadProg`/`InstLPOK` hypotheses only
  the removed arms needed (`majorToCtor_refines'`, `majorToCtorE_of`).
* **The job** (`record_job`): the record's check alone (`and_pin_ok`, `and_block_named`,
  `rom_and_pin`, the reason `R_AND_MUST_BE` and the ROM's `And` block go; the lifted quotient pins
  are slots 24‥25 of the structured region, `ciSlots` 26). `recordJobE_refX` and `JobM.ofDrop`
  lose the pin step and its write set (`apA`/`apC`, `checkerProg_apW`); `recordJobE_refX` at
  `maxHeartbeats 400000` (commented: the model's continuations unfold in one proof).
* **The canonical form** goes (`canon_*`, `cv_canon_eq`, `ci_canon_*`, `canon_eq_list`,
  `DeclCanon{Expr,Expr2,Rules,Names,Info}`); the record equalities stay. `pinLinkOk`'s renaming of a
  level parameter (the twin computes it on read-back levels) is `param_rename` against our own
  `paramRename` (`PinListRef`), with `findIdx_denote` and `denoteNList_get` ported from the twin's
  removed `Bridge/Checker/Canon.lean`. General lemmas of removed files moved: `KeepsScr`
  (`KeepsScr.lean`), the cut pool's readers (`Front/StateDR.lean`), `decRBlk_dec`,
  `denoteCIList_length` (`DecRBlk.lean`).
* **The pin table** (`Tiers.PinsFull`, `pin_at`, `intern_reserved_pins`): slots below 48 at word
  `1 + i`, `quotMkName` (48) at word 71, the literals' names (49‥62) at word `24 + i`; words 49‥51
  unused. Every slot and word constant renumbered, in the L code (`pin_at(k)`, direct `PINS` reads,
  `pin_range_has` ranges, `std_ax_family` slots) and the proofs.
* **Generated data**: the program (2130 functions, 0 stubs) and the call closures, `checker.s`,
  `pins.bin` (con-leche's five variants: `PIN_VARIANTS` 5 in `asm_file.py` and `e2e.py`),
  `Reasons.lean`/`reasons.h`; the built-in prelude is the twin's 36 chunks.

## 3. Deviations

None new.

## 4. Checks (final tree)

* `scripts/gates.sh --all`: all OK (`links` after `overview-links.sh --update`: two moved anchors in
  OVERVIEW.md; `shake`: 19 imports deleted, 5 the build needs allowlisted).
  `provenance.py check --strict`: 1810 citations, all exact at con-ron 7f99e241, con-leche
  1982aee7; no marker left. `asm_file.py --check` current.
* `scripts/lake build ConAgua ConAguaAsm @con-ron/ConRonBridge`: green, no warning, no `sorry`, no
  new axiom.
* `diff-e2e --refs` (con-ron 7f99e241 built in `_tmp/ref/con-ron-7f99`): 843/843 agree (477
  accepted, 366 not), REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0. `iff_rec_opaque`,
  `prop_eta_rec_opaque`: exit 0. `tests/corners`: 9 agree, 1 INCOMPLETE (`natval_escaped_digits`,
  D60, as before).
* Census: 1700/1716 targets proven, 0 sorry, e2e cone 100.0 %.
* `Init` exports (`--jobs=1`, `instructions:u`, one run each): lean4#17106's (68 502 declarations)
  and nightly-2026-12-12's: accepted, 242.49 G and 242.81 G; master declines both at `String` (no
  variant's UTF-8 certificates: the #668 variant is missing; 23.24 G and 23.28 G to the decline).
  On the `Init` fixture `_tmp/fixtures/init/init435.ndjson` both accept: master 204.280 G, this
  branch 204.314 G (+0.017 %).

## 5. Open points

* None. After landing: `lake env true` in the main tree, the shared-cache refresh, the con-ron
  build copy to `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-7f99`;
  PLAN.md step 5).
