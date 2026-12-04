# Lane ronsync14: the con-ron sync 485d8a3f → a2c19727

Lane of 2026-12-04 (Opus), con-ron `485d8a3f → a2c19727` (117 commits: con-ron's `renovation`
branch, tasks #172–#186 and #191, landed by #204), con-leche `f619b393 → e9368082` (40 commits:
#630, #632, #644, #645). Both revisions are local, not yet pushed (fetched from `~/p/con-ron`,
`~/p/con-leche`). Branch `ronsync14`, worktree `_tmp/wt/ronsync14`.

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
fails on missing objects), then the bump again. Not needed once both are pushed.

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
