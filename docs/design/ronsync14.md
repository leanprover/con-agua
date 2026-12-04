# Lane ronsync14: the con-ron sync 485d8a3f → a2c19727

Lane of 2026-12-04 (Opus), con-ron `485d8a3f → a2c19727` (117 commits: con-ron's `renovation`
branch, tasks #172–#186 and #191, landed by #204), con-leche `f619b393 → e9368082` (40 commits:
#630, #632, #644, #645). Both were first local (fetched from `~/p/con-ron`, `~/p/con-leche`),
then pushed; the bump was run again from GitHub (`bf57eeee7`). Branch `ronsync14`, worktree
`_tmp/wt/ronsync14`; helpers `ronsync14-front`, `ronsync14-install`, `ronsync14-core`.

## 0. Footprint

`_tmp/bump-a2c19727/report.{txt,md,json}`. con-ron: definitions 49 changed, 36 new, 21 removed;
types 3 changed (`IIndCaps`, `BlockShape`, `NestCtx`); theorems 41 changed, 49 new, 13 removed.
con-leche: definitions 39 changed, 43 new, 3 removed; types 5 changed, 2 new. L items to
re-check: 100 (88 citations changed, 11 gone, 63 through a changed helper); 278 citations moved,
465 comment-only. Declarations of ours affected: 531 (324 theorems) in 203 files, 143 more
through a changed type only. Changed twin definitions nothing of ours cites: 149 (62 new, 24
removed). `pins/` moved (the v4.36.0 prelude: no quotient record); 54 files of test
expectations moved. Toolchain unchanged (v4.36.0).

**The bump.** `bump-con-ron.sh` fetches an unpushed con-ron from the local checkout, but not
the con-leche that con-ron's manifest pins: `lake update` failed to fetch e9368082 from GitHub.
The fix was by hand: `git fetch --refetch ~/p/con-leche e9368082` into the worktree's private
`.lake/packages/con-leche` (a `tree:0` partial clone, so a plain fetch from the local repository
fails on missing objects), then the bump again. Not needed once both are pushed. A second run
of the bump at the same revision (to re-pin from GitHub) re-inserted the `GONE` markers (`update
a2c19727 → a2c19727`) and overwrote the shared `_tmp/bump-a2c19727/report.*`: the duplicates were
reverted, and the report regenerated from the main tree (`_tmp/ronsync14/report-485d-a2c1/`).

**Markers after the bump**: 162 lines in 18 files (`Front/IndApply` 60, `Arena/IndParts` 31,
`Scan/Key` 14, `Arena/IndInstall` 14, `Arena/RecCheck` 9, `Arena/DefEq` 7, `Arena/IndPos2` 6,
the rest ≤ 4).

**Build after the bump** (first layer; everything above it is blocked): `Arena/RecLayout/CapsDec`
(`IIndCaps.flags`), `Arena/IndIface` (`BlockShape`, `NestCtx` one field more each),
`Arena/KnotMono2` (`smono_derive` for `stuckIrrel`, `defeqStuck`, `defeqLazy`, `defeqBody`: the
stuck fallback takes `mode` and calls `recEtaCert`), `Arena/DeclKindEnvOne`,
`Arena/IndDeclConstsTwin`, `Scan/KeyLink` (`keyAt`'s five flag keys), `Scan/EscSpec`
(`keyTable`).

## 1. Work queue (by upstream item)

* **Flags (#630)**: the scanner's five type-record keys and slots (`keyAt`, `scanIndType`,
  `indMember`), `isReflexive` optional; `IIndCaps.flags` in the ROM's caps encoding (`CapsDec`,
  `CIRead.rciCaps`); `BlockShape` flags (`readBlockShape`, `blockFlagsOf`, `flagsAt`,
  `derivedFlags`, `projAllowed`, `projMembers`, `boundedProp`, `noRules`); the install's checks
  (`blockFlagsCheck`, `memberFlagsCheck`, `membersFlagsCheck`, `majorsFlagsCheck`,
  `largeElimFlagOk`, `checkBlockBound`); `validateIndD`'s `blockFlagsErrD`; `installIndD`'s
  `indTypeRecFlags`; `nestFrame`/`nestFrameSorts`; `checkStructFieldSortsI`.
* **Lifted `Quot`**: `quotPinOf`, `quotPinHitAt`, `quotLifted`, `quotAt`, `quotPinHit`,
  `quotStoredLifted`, `quotFormOk`, `checkQuotRecord`; the lifted pins of `Quot`/`Quot.sound`
  (the twin interns con-leche's `quotAOf true`/`quotSoundAOf true`; L needs them as ROM data);
  the built-in prelude without the quotient record (`Checker/Prelude`, `P28`–`P61`).
* **Recursor η (#632)**: `recMajorEta`, `recEtaPartial`, `iotaRecSpine`, `recEtaTele`,
  `recEtaCert`, `stuckIrrel` (now with `mode`), `defeqStuck`; `IIndCaps.eta` is read.
* **Rule-less recursors, #644, #645**: `ruleOut`, `consBlockRecsBareTemp`,
  `checkBlockTail(Stream)`; `generatedRules`, `blockRecInfosTF`, `sumRules`, `motiveLevel?`
  removed (L's `generatedRule*`, `ruleCopy`, `rulesToErec*`, `recInfoRec`, `blockRecInfosTF`,
  `sumRules*`, `motiveLevelL` go with their proofs); `iotaFrame`, `iotaRecOf`, `recKExpected`.

## 2. Interfaces (stage a, lead)

* **Caps flags.** `IIndCaps.flags : Option IndFlags` is a ninth caps word `Caps.flags`
  (`RecLayout/Caps.lean`): `0` none, else `32` plus the mask `isImpredicative` 1, `isK` 2,
  `hasProjections` 4, `hasEta` 8, `hasLargeElim` 16 (`flagsOfWord`, `flg?` in `EnvRec.lean`).
  Installed records carry none (`block_caps_fin` writes `0`); the front's type records carry the
  declared flags (`ind_caps(q, f)`); the ROM's constants carry none (`capsFits` requires it,
  `rci_caps` writes `0` with the scalars). `caps_eq_b` compares the flags words (the twin's
  `IIndCaps` equality includes them).
* **BlockShape** (IW) is 12 words: `p + 9` present flag, `p + 10`, `p + 11` the flags slice
  (`decBF`, `decFL`; both slice words are read always, so a decoded record is 12 words below the
  top). **NestCtx** is 14 words: `bound` at `p + 13`.
* **Reasons.** `scripts/reasons.py --add` gave the twin's 12 new messages; the front's two flag
  messages (`blockFlagsErrD`, a string the script does not see) were added by hand
  (`R_AN_INDUCTIVE_TYPE_RECORD`, `R_THE_INDUCTIVE_BLOCKS_TYPE`).

## 3. Lifted `Quot` (lead)

* L: `quot_pin_of`, `quot_pin_hit_at`, `quot_lifted`, `quot_stored_lifted`, `quot_form_ok`;
  `quot_pin_hit`, `quot_at` restated over them; `check_quot_record` checks the form
  (`R_QUOT_SOUND_S`).
* ROM: the lifted pins (`quotAOf true`, `quotSoundAOf true`) are two new entries at slots `25`,
  `26` of the structured region (`romQuotLiftedVals`), read by the new stub `rom_quot_lifted(i)`
  (spec `RomQuotLiftedRef`, proof `romQuotLiftedRef_of`, as `rom_ci`'s). No existing slot moved.
* Proofs: `QuotPinSim.ql`; `quotPinOf_sim`, `quotPinHitAt_sim` (the old `quotPinHit_sim` with the
  pin given), `quotLifted_sim`, `quotPinHit_sim`, `quotAt_sim`, `quotStoredLifted_sim`,
  `quotFormOk_sim`; `QuotSims.qfo`. `cqr_ref`/`cdq_ref` take the fold invariant
  (`∃ env, FoldOK env fe a`, as `cda_ref` does): the Bridge's `quotFormOk_run` needs the pins'
  and the environment's invariants, and `quot_stored_lifted` reads the stored `Quot`'s names,
  which denote by `IFEnvOK.hit`.
* The built-in prelude is the twin's 46 chunks (no quotient record).

## 4. The feature flags, front (helper `ronsync14-front`)

* con-leche's `Key` gained five constructors (`kHasEta`, `kHasLargeElim`, `kHasProjections` after
  `kForallE`; `kIsImpredicative`, `kIsK` after `kInductive`): L's key codes stay `Key.ctorIdx`
  (+3 for 15‥23, +5 from 24) across `Scan/*` and `Front/*`, so the link statements are unchanged.
  `keyAtG1`/`keyAtG2` read the new keys (up to length 15); `ESCW` 376 → 426 bytes, `escKeyLen` 70.
* The validator's type loop has five optional flag arms (bits 2048‥32768); the required mask is
  2039, so `isReflexive` is optional (checked to be a boolean, then dropped). The type record's
  slot 6 (formerly `isReflexive`) is the flags word `tyFlagsW` (presence bit, plus 32 × bit when
  true); record sizes and strides are unchanged. `indTypeLoop_link` at `maxHeartbeats 1600000`
  (commented).
* `validateIndD`'s `blockFlagsErrD`: the new `vi_flags_go` and an agreement check;
  `installIndD` writes `indTypeRecFlags`' word through `ind_caps(q, f)`.

## 5. The feature flags, install; rule-less recursors (helpers `ronsync14-install`)

* `read_block_shape` (the old reader), `read_block` (`{ p with flags := blockFlagsOf block }` as a
  fresh 12-word copy through `block_shape_pack`), `block_flag_recs`, `block_flags_all`,
  `block_flags_of`; `block_shape_{derived_flags, flags_at, no_rules, bounded_prop, proj_allowed,
  proj_members}`, `proj_members_from`. Flags travel as one word everywhere (`flagsOfWord`; `32` is
  the default flags), so the flag checks are bit tests.
* `blockCapsAt` (`hasEta`), `nestCtx` (`bound`, word 13), `checkBlockFlags` and its parts
  (`block_flags_check`, `member(s)_flags_check`, `large_elim_flag_ok`, `majors_flags_check`,
  `block_flags_agree`), `checkBlockBound` (`block_shape_no_prop`: a fresh copy),
  `consBlockRecsBareTemp`, `ruleOutAll`, `streamKCheck`, `recKExpected` (`flagsAt 0`'s `isK`),
  `nestFrameSorts`, `checkStructFieldSortsI` (`R_A_CONSTRUCTOR_FIELD`), `checkBlock`/`declTables`
  over `projMembers`.
* Removed with their proofs: `generated_rule_nested`, `generated_rules_remap`, `generated_rules`,
  `rule_copy`, `rules_to_erec(_go)`, `block_rec_infos_tf`, `sum_rules(_go)`.
* Found while proving: `block_shape_derived_flags` read the constructor's field count from the
  constructors slice instead of the first constructor record (fixed before any verdict run).

## 6. Recursor η and #644 (helper `ronsync14-core`)

* `rec_major_eta`, `rec_eta_partial` (aborts when the major index plus one overflows a word: a
  capacity check, as `eta_ctor_partial`'s), `iota_rec_spine`, `rec_eta_tele`, `rec_eta_cert`;
  `stuck_irrel` tries recursor η both ways first; `defeq_stuck`'s L code is unchanged.
  `iota_rec_spine` on a non-application calls `whnf_app_iota` with the empty slice directly (same
  result as `head_and_args`' empty slice, whose top-in-bounds fact `CoreS` does not give).
  Proofs: `DefEqRecEtaModels.lean`, `DefEqRecEta.lean`; `si_ref`'s two new arms; `KnotMono2`.
* #644: `iota_frame` returns six words (no motive level); `motive_level` removed with its proofs.

## 7. Integration (lead)

* `checker_prog.py` (with `CHECKER_PROG_BUILT_ONLY=1` while proofs were still open): 2021
  functions (was 1996), 0 stubs; the call-closure lists regenerated; the hand-kept closure lists
  (`imFns`, `dcFns`, `dc0Fns`, `declExtFns`, the nine `arm*Fns`) take the new callees and drop the
  removed functions (computed by a closure script over `checkerProg`).
* `checker.s`, `pins.bin` regenerated (`pins.bin`: the prelude without the quotient record).
* `diff-e2e --tests` (con-leche e93680820): 829/829 agree (470 accepted, 359 not), the new
  fixtures (`ind_flags_*`, `mutual_rec_motive_redex`, …) included. `tests/corners`: 9 agree, 1
  INCOMPLETE (`natval_escaped_digits`, D60, as before).

## 8. Proofs after the port (helpers, second round)

* Install: `FlagsAt` (`derived_flags`, `flags_at`, `bounded_prop`), `RbFlags` (`block_flag_recs`,
  `block_flags_all`, `block_flags_of`, `read_block`), `readBlock_refinesC` at fuel n+6, IcaW
  (`block_caps_one` through `flags_at`), `nck_spec` (word 13), `RuleOutAll`, `cbrbt_ok`,
  `ProjMembers` (`pmRefS_of`), `TailStream`/`Tail`/`TailRef` at the rule-less generated family
  (`genRecCheck_bareWF`), `PosFrameSorts` (`nfs_ref`), `BlockBound` (`cbbRefS_of`),
  `BlockFlagsModels`/`BlockFlags` (`cbfRefS_of`). Model names that clashed were renamed
  (`nrW` → `bnrW`, `papW` → `bpaW`, `bfaW` → `bfagW` for `block_flags_agree`); `mfcE` at
  `heartbeats 1000000` (commented).
* `read_block` writes the flags into a fresh 12-word copy (`block_shape_pack` takes the three
  flags words), not in place: nothing proved the shape's data lies outside words 9–11.
* `caps_eq_b`'s flags-word lemma is proved by a 32 × 32 `decide` over the low five bits
  (`flagBits_low`), not `bv_decide` (native axioms).
* Checker: `BlockRefsProg` discharges `CbfRefS`, `CbbRefS`, `PmRefS` and the frame-sorts
  hypothesis; the arm bundles (`ArmsT`, `DefnArmT`, `CrsProgPB`) take `RomQuotLiftedRef`; the
  hand-kept closure lists (`JobsClosed`, `BuildClosed`, `CrsKeepPB`, `CmpStashFrame`,
  `IotaArmTrees`, `armAbsFns`) follow the program. Shake: 50 imports deleted, 34 the build needs
  allowlisted.

## 9. Checks (final tree)

* `scripts/lake build`: 5015 jobs, green. No `sorry` in the sync's diff, no new axiom
  (`bv_decide` replaced; the axiom guards build).
* `scripts/gates.sh --all`: 17/17 OK. `provenance.py check --strict`: 1692 citations, all exact
  at con-ron a2c19727, con-leche e9368082; no marker left (162 after the bump).
* `asm_file.py --check`: current (`pins.bin` changed with the prelude). `check-asm` OK.
* `diff-e2e --refs` (con-ron a2c19727 built in `_tmp/ref/con-ron-a2c1`, `con-ron-lean-twin`):
  829/829 agree (470 accepted, 359 not), REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0.
  `tests/corners`: 9 agree, 1 INCOMPLETE (`natval_escaped_digits`, D60, accepted).
* Census: 1572/1588 targets proven, 0 sorry, e2e cone 100.0 %; the one `todo`
  (`maxNatSizeDefault`) is as on master.

## 10. Open points

* No new deviation. Two places where L's code path differs from the twin's with the same result
  (not rows of `docs/deviations.md`, listed for review): `iota_rec_spine` on a non-application
  calls `whnf_app_iota` with the empty slice directly; `rec_eta_partial` aborts (capacity) when
  the major index plus one overflows a word.
* `bump-con-ron.sh` does not fetch an unpushed con-leche into the package checkout (§0); a second
  bump at the same revision re-inserts the `GONE` markers and overwrites the shared report.
