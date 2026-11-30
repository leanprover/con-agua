# Lane ronsync12: the con-ron sync d4857e19 → 56d3c2f1

Lane of 2026-11-30 (Opus), con-ron `d4857e19 → 56d3c2f1` (#189's merge commit b7cdb73e and task
#190, 10 commits), con-leche `d8e621ea → b3998526` (#639 and #640, 12 commits). Both revisions
are pushed; `scripts/bump-con-ron.sh` fetched nothing (the reference clones had them).

## 0. Footprint

`_tmp/bump-56d3c2f1/report.{txt,md,json}`.

**Upstream.** Both tasks change the executed checker (con-ron's binary differs from the previous
pin on exactly the 13 new con-leche fixtures).

* con-leche #639 (con-ron #190): the JSON string decoder `unescape` is replaced by `unescapeGo`,
  which decodes each raw run up to the next backslash (`runEnd`) with `String.fromUTF8?` and each
  escape on its own (`escChar`, `hex4` by arithmetic); a `\u` escape of a surrogate must be a high
  one followed by a `\u` escape of a low one, else the string is an error (`ErrTag.badSurrogate`;
  before, a lone surrogate decoded to U+FFFD). `hex3`, `utf8Of`, `replacementChar` are gone. A scan
  error tagged `badUtf8` or `badSurrogate` is now `.invalid` (exit 1) instead of `.internal`
  (`ScanErr.toError`, the twin's `scanErrToError`, used by `feedChunk`/`applyFinalLine`).
* con-leche #640 (con-ron #190): `IndTypeRec`/`IndRecRec` carry `all` (a required key: the key
  masks become 2047); `validateIndD` checks right after resolving the type names that every type
  and recursor record's `all`, resolved, is the block's type names in order (`allMismatchD`), else
  `.invalid`.

**Report.** con-leche: definitions 20 changed, 7 new, 4 removed; types 4 changed (`ErrTag`,
`IndTypeRec`, `IndRecRec`, `ScanStop`); theorems 8 changed, 14 new. con-ron: definitions 5
changed, 2 new; theorems 4 changed, 4 new. L items to re-check: 36 (33 citations changed, 9
gone, 25 through a changed helper); 65 citations moved, 27 comment-only. Declarations of ours
affected: 160 (94 theorems) in 44 files, 54 more through a changed type only. Changed twin
definitions nothing of ours cites: 25 (6 new, 4 removed). `pins/` did not move; con-leche's test
expectations did (13 new fixtures). Toolchain: upstream still v4.36.0.

**Patches.** All eight apply. `con-ron/0002` (bridge toolchain) gets one more site:
`allMismatch_loop_run`'s loop hypothesis in the `Prod` shape our toolchain's `do` elaborator
builds (upstream's toolchain builds an `MProd` with a `have _r`).

**Markers**: 67 after the bump, 0 after the port (`provenance.py check --strict`: all exact).

## 1. What was mirrored (by upstream item)

| upstream | L |
|---|---|
| #639 `unescapeGo` (Stage B's validator) | `Scan/Str.lean`: `u_next(j, e, v)` returns `0` for a low surrogate or a high one without a following `\u` escape of a low one (`hex4` at `j + 8`, `0xDC00 ≤ w < 0xE000`); the loop fails when `u_next ≤ j`. `hex3` deleted; `hex4` computes `((a·16 + x)·16 + y)·16 + z` as upstream. The per-run UTF-8 validation (D17) now matches upstream's structure (`runEnd` + `fromUTF8?` per run). Citations: `unescapeGo`, `escChar`, `runEnd`. |
| #639 `unescapeGo` (the decoder writing into the pool) | `Front/Unescape.lean`: `esc_one` answers `(0, 0, 0)` for a low surrogate; `esc_sur` reads the second escape with `hex4` and answers `(0, 0)` without a low half (then `esc_one` fails and `str_put_esc` aborts; Stage B rejected such a string already). The U+FFFD paths are gone. |
| #639 `scanErrToError` (`badUtf8`/`badSurrogate` → `.invalid`) | **Not mirrored: deviation D59** (Temporary). Stage B's models answer only "accepted up to here" or "not" (`okW`, `encLine`), so `front_run` cannot tell a non-`String` string from other syntax errors: such a line ends the run with `ok N`, exit 3, where the twin rejects. Sound (exit 3 claims nothing); `diff-e2e` counts it as agreeing (not accepted). The fix would carry the first error's tag through every Stage B model and its link to `scanLineFwd`. |
| #640 `all` in `IndTypeRec`/`IndRecRec` | `Scan/Records.lean`: the key masks are 2047. `Front/IndFields.lean`: the type and recursor records are 13 words (`all` as an `IFL` slice of name ids at words 11, 12; `ind_slot(kind, 1) = (5, 11, 0)`). |
| #640 `allMismatchD` | `Front/IndApply.lean`: `ifl_eq` and `vi_all_go` (types `f = 0`, recursors `f = 1`): each record's `all` is looked up into a fresh `IFL` slice and compared with the type names; a mismatch looks up the record's own name (the twin's message reads it) and fails with the new reject reasons `R_INDUCTIVE_TYPE_LISTS`/`R_RECURSOR_LISTS` (`scripts/reasons.tsv`; `reasons.py --add` does not see them, the message is built in `allMismatchD`, so the rows were added by hand). Stride 11 → 13 everywhere. |
| con-ron/con-leche olean emitter (`Emit.tyStep`/`recStep`), the naive specifications (`naiveUnescape`, `naiveHex4`, …), con-leche's own `validateIndF`/`allMismatchF`/`feedChunk`/`applyScanned`/`scanChunkGo`, `ErrTag.describe` | Not executed by L (L reads NDJSON only, cites the twin's versions, prints no scanner message). |

## 2. Proofs

* `Scan/StrLink.lean` (rewritten, about +400/−330): `escCL` is con-leche's escape at a backslash
  (`Except ErrTag (Char × USize)`); `unescapeGo_esc`, `unescapeGo_run` (with `runEnd_spec`),
  `unescapeGo_end`; model side `unescN_skip`, `unescN_restart`, `unescN_esc`; the induction
  `unesc_main` (strong induction on the body position: a raw run is one `fromUTF8?` against
  `utf8ValidN` of the run, an escape one `escCL` step). `scanString_eq` keeps its statement. The
  old `valid_split`/`EndsChar` machinery (bytes collected, validated at the end) is gone.
* `Front/UnescapeLink.lean` (helper): `strR_body` now concludes `unescapeGo … 0 "" = .ok str`;
  `esc_main` over a `String` accumulator; `strPutEsc_link` unchanged, `strPutEsc_spec` loses the
  `hex3` lookup.
* The `all` port (helper): `IndRel` (`TyF`/`RecF` state the `all` slice; stride 13),
  `IndFieldsSpec`/`IndFieldsLink2/3` (the loops carry `al`), `IndApplySpec` (`iflEq_spec`),
  `Verdict/FrontViE` (`viAllGo_specE`, `allGo_ref`), `Verdict/FrontOrderE` (`VPre` with the
  agreeing-`all` facts, `allMismatchD_some`, the verdict theorem `validateIndD_all`),
  `IndValidTwin` (`VFacts.allT/allR`, `allMismatchD_none`), `IndApplyRefine9` (`validate_ref`
  steps through both `vi_all_go` calls), `Checker/TwinCaches` (`keeps_allMismatchD`), and the
  stride in `IndApplyRefine2/3/5/7/8`, `IndInstallRefine3/4/5`, `FrontPreOK2`.
* Mechanical: the `hex3` lookup hypothesis dropped from the scanner specs (`Scan/Line`,
  `RecordsSpec`, `LineRec`, `Fields`, `ApplyExpr`, `ValidatorLink`, …), `RecordsLink`'s loops take
  one more argument (`tuple_ex` up to 11 components), `Arena/IndT/PosFkc.lean` imports
  `ConLeche.Verify.InferLeaves` (`whnf_WScoped` moved there upstream).
* ConAgua total: 77 files, +1898/−1427 (generated program files included). The ladder was not
  run (a sync that changes L code). No `sorry`, no axiom added; the axiom guards are unchanged.

## 3. Checks

* `scripts/lake build`: 5076 jobs, green. `gates.sh`: all 16 OK (after `overview-links.sh
  --update`: `vendor/UPSTREAM`, a citation line in the twin, and the `docs/deviations.md` anchors
  moved by D59, repointed in OVERVIEW.md).
* `diff-e2e --tests` (con-leche b3998526's expectations): 781/781 agree (449 accepted, 332 not),
  kind differs 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0. The new fixtures: `ind_rec_all_bad`,
  `ind_type_all_bad` reject (exit 1) as con-leche; `ind_rec_all_missing` exit 3 as con-leche;
  `str_escape_surrogate_pair`, `name_surrogate_pair` accept; the eight `str_*` and two `name_*`
  non-`String` fixtures exit 3 where con-leche rejects (D59).
* `provenance.py check --strict`: all exact. `bump-con-ron.sh --check` ok. `reasons.py --check` ok.
  Census (`--no-build`): critical path 100.0 %, 0 sorry sources.
* **Environment**: the toolchain's `ld.lld` wrapper points at a garbage-collected nix store path
  (`…-elan-4.2.4/nix-support/ld-wrapper.sh`), so no Lean executable links (`romgen`,
  `con-ron-lean-twin`), and the old `romgen` cannot run (its glibc is gone too). `checker.s` was
  emitted with `lake env lean --run ConAgua/Checker/AsmEmit.lean` (what `asm_file.py` runs) and
  cross-checked (both parsers agree, `check-asm` OK, `checkerFile_eq` builds). `pins.bin` could not
  be regenerated (`Rom/Gen.lean` does not run in the interpreter): it is unchanged, and
  con-leche's `pins/` did not move. `diff-e2e --refs` could not build `con-ron-lean-twin`; instead
  con-ron 56d3c2f1 (Rust, built in `_tmp/ref/con-ron-56d3`) was compared with the checker on every
  e2e fixture (below).
* con-ron 56d3c2f1 (`--jobs=1`) against the checker on the 660 e2e fixtures: accept/not-accept
  differs on 0 (373 accepted by both); where the checker rejects or declines, con-ron says the
  same on every fixture; the only other differences are the 10 D59 fixtures (con-ron 1, the
  checker 3).
