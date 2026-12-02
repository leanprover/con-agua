# Lane ronsync13: the con-ron sync 56d3c2f1 → df9311ae (IN PROGRESS, not landed)

Lane of 2026-12-02 (Opus), con-ron `56d3c2f1 → df9311ae` (tasks #195, #196), con-leche
`b3998526 → f619b393` (#641, #642). Both revisions are local, not yet pushed (fetched from
`~/p/con-ron`, `~/p/con-leche`). Branch `ronsync13`, worktree `_tmp/wt/ronsync13`.

## 0. Footprint

`_tmp/bump-df9311ae/report.{txt,md,json}`. con-leche: definitions 7 changed, 106 new, 75 removed;
types 18 new, 4 removed; theorems 6 new, 397 removed (the `Scan/Naive`, `Scan/Equiv*` proofs).
con-ron: definitions 5 changed, theorems 3 changed. L items to re-check: 86. All eight patches
apply unchanged. `pins/` did not move; six new con-leche fixtures. Markers after the bump: 134.

**Upstream.** #641 changes the executed scanner: escaped keys (`keyOfMember`: `keyAt`, else
`unescapeGo` + `Key.ofString`), escaped `binderInfo`/`hints`/`natVal` spellings (slow paths through
`scanString`), `-0` as an index (`numEnd`, `readNatAt`, index lists start at `-`), the header's
value a strict JSON value (`skipValue` family instead of `skipBraced`), no blank-line record
(`LineRec.blank` gone, the scanner refuses it), records keep binder name/info and `letE`
name/`nondep`. The line locality lemma (`scanLineFwd_eq`/`scanLineSpec`) is gone with
`Scan/Naive`; con-leche's chunk theorem is now `parseChunks_toOption_parseBytes` (successes only).
#642 is modular-mode only (L has no modular modes, D50).

## 1. What is done (commits on `ronsync13`)

* L scanner (Stage B): `key_end` hands a backslash to `str_close`; `num_end` takes `-0`;
  `number_end`; `key_of_member` (`key_at`, else `key_slow`); `spell_slow` (the three slow
  spellings, `esc_eq`/`esc_digits` after `scan_string`); index lists take `-`; the header through
  `skip_value` (`Scan/Skip.lean`, seven mutually recursive L functions, helper lane, with
  `Scan/SkipLink.lean`: `skipValue_eq`); no blank line. Specs: `Scan/{Leaves,Values,Member,
  RecordsSpec,Line}` build; the slow paths' specs are one hypothesis each
  (`L.Scan.Values.EscOK`, `L.Scan.Skip.SkipOK`), discharged from the program table in
  `Scan/SlowOK.lean`.
* The escaped-text functions `esc_next`, `esc_eq`, `esc_digits`, `key_slow` (`Scan/Esc.lean`,
  `Scan/EscLink.lean`, helper lane) against `Scan/EscSpec.lean` (`decN` = con-leche's
  `unescapeGo` of a body, `keySlowN`, `escEqN`, `escDigitsN`, the constant `ESCW`).
* Links: `LeafLink`, `LitLink`, `Link`, `StrLink`, `ValuesLink` (the slow paths:
  `spellSlow_link`, `keyOfMember_eq`; `Scan/StrBody.lean`: `scanString_body`, moved
  `unescapeGo_noesc`/`hasEscape_false` out of `Front/UnescapeLink`), `RecordsLink`, `LineLink`,
  `ValidatorLink` build.
* Stage C: `line_rec` (header via `skip_value`; `natVal` payload `16` only for digits between
  the quotes, `natFast`, else `18`), `read_nat` reads `-0`, `rec_nat_list`/`ls_put`/the
  level-parameter and inductive id lists take `-`, `hints_val` reads an escaped spelling
  (`hints_word`), `front_line` (no blank-line abort; a bad string counts only with a newline
  after the line, see §2). `Front/{Fields,FieldsLink,FieldsExpr,FieldsExprLink,FieldsDecl,
  FieldsDeclSpec,FieldsDeclLink,LineRec,LineRecLink,NatDecLink,LineRefine,IndFieldsSpec,
  IndFieldsLink,IndFieldsLink2,ApplyExprRefine,ApplyDLineRef,FrontPreOK2}` build.
* `Checker/Prog*.lean`, `Checker/Asm*.lean` regenerated once (`checker_prog.py --no-build`), not
  yet built; the closure lists (`nv_fns` etc.) not yet regenerated.

## 1b. Done in the second session (2026-12-02, Opus)

* `checker_prog.py` with build and closures (`newline_from` is in `nvFns`); `Checker/Prog*`,
  `Checker/Asm*` build; `LineRef` builds.
* **ChunkBridge** (D62): `ChunkBridge.scanLineFwd_extract` (a last line that scans in place scans
  the same from a copy, from `scanLineFwd_spec` alone); `DriverRefine.finishFrom fin` (the flag:
  `finalLine` reads the tail in place or from `b.extract tail b.size`), `parseFin`,
  `parseBytes_eq`, `parseChunks_eq`, `parseFin_eq`, `finalLine_ok`; `FrontRunRef`'s theorems take
  `fin` (`finishFrom_scanBad` needs `newlineFrom b i = true`, which `front_line`'s claim carries);
  `PreludeRef` uses `false`, the stream's sites (`FrontStageE`, `CmpVModes`, `CompareChain`,
  `PipeRest`) `true`. `parseChunks_single` is gone. D62 recorded in `docs/deviations.md`
  (Deliberate): accepted by the maintainer's ruling of 2026-12-02.
* `import all ConAgua.Scan.{Esc,Skip}` in the whole-program checks; `frontAllProg` gets
  `newline_from`, `hints_word`; `FrontSafeE` at `keyOfMember`; `PrepProgHoist`'s hoist lookups at
  1 000 000 heartbeats.
* `checker.s` regenerated (`pins.bin` unchanged). `diff-e2e --tests` (f619b393, binary of this
  tree before D60/D61): 786/786 agree, exit codes equal fixture by fixture (the six new ones
  included).
* con-leche f619b393's binary: `_tmp/ref/con-leche-bin/f619b393/con-leche`. D60/D61 corner
  fixtures: `_tmp/ronsync13/fx/` (made by `_tmp/ronsync13/mkfx.py` from `nat_divmod_ok`);
  con-leche: `natval_escaped_digits` 0, `natval_escaped_wrong` 1, the six bad-string ones 1.

## 2. Open (in order)

1. **Closures**: `scripts/checker_prog.py` with build and closures (`newline_from` must enter
   `nvFns`: `LineRef.lean`'s `frontLine_specE` lifts it with `callW_spec`). Then finish
   `Front/LineRef.lean` (two `k_newline_from` arm applications: the arms test `r.headD 0`).
2. **`ChunkBridge`**: `parseChunks_single` (exact `parseChunks [b] = parseBytes b`) is no
   longer provable from the vendored lemmas: con-leche removed line locality, and the error value
   of a scan of the carried tail is not determined by `scanLineFwd_spec` (successes are). Plan:
   `finishFrom` gets a flag for the final line (`applyFinalLine st b tail` vs `applyFinalLine st
   (b.extract tail b.size) 0`), `parseChunks [b] = StateD.init >>= finishFrom true …`
   (unfolding, as before), the final-line step lemmas from `scanLineFwd_spec` (the record of a
   line is its `lineRest`'s, `bytes_extract_tail`), and `FrontRunRef` stated for both flags
   (prelude `false`, stream `true`). The bad-string claim needs `newlineFrom b i = true`, which
   `front_line` now provides (it answers `(0, 0)` instead of `(2, c)` for a last line with no
   newline): a new completeness deviation **D62** (exit 3 where the twin rejects, only for a
   non-`String` string on a last line with no newline), unless a shift-invariance lemma for the
   scanner's error tags is proved.
3. **D60/D61** (coordinator, 2026-12-02: fix in this sync, rows in `docs/deviations.md` to go):
   D61 — `spell_slow` passes the bad string's code (`18446744073709551614 ≤ e → return e`), the
   binder records' `smask` gets `binderInfo`'s bit, the `def` record `hints`', the line's
   `natVal` arm propagates it (Stage B `lineN`, Stage C `lrArmLit`), and the links follow D59's
   pattern (`KeyStep` with `smask`, `ResAgree`). D60 — `node_lit` for payload `18`: decode the
   escaped digits (`esc_next`) into the limb pool with `nat_mad` digit by digit, value against
   `decimalValue?` of `decN`; `ExprR`'s `natVal` case `18` gets the relation. Fixtures for both
   (escaped `natVal` digits → 0; non-UTF-8 / lone surrogate in `binderInfo`, `hints`, `natVal` →
   reject), checked against con-leche f619b393.
4. Full build; the rest of the fallout (Checker, Verdict, Final modules not yet reached).
5. `asm_file.py` (`checker.s`, `pins.bin`: `LITS` grew to `truefalsenull`, `ESCW`/`escKeyLen`
   are new ROM constants), `check-asm`.
6. Provenance: 131 `CHANGED` markers left (`provenance.py check --strict`); citations of the new
   functions.
7. Gates (`scripts/gates.sh --all`), `diff-e2e --tests` against f619b393's expectations
   (`meta_line_free` 3, `meta_line_free_int` 0, `meta_line_not_json` 3, `json_escaped_key` 0,
   `json_escaped_spelling` 0, `json_neg_zero` 0), `--refs` with con-ron df9311ae.
8. `vendor/README.md` bump line, OVERVIEW anchors, velocity line, merge.

## 3. Choices made

* The slow paths' specs as one hypothesis (`EscOK`, `SkipOK`), not as `p.lookup` lists, so that
  the long positional hypothesis lists of the scanner specs grow by one argument each.
* An escaped `natVal` is payload `18` in the single pass (until D60 is fixed: `expr_node` aborts
  on it); the decision "digits between the quotes" is con-leche's fast path condition
  (`natFast`), so the link needs no fact about decoding.
* `hints_val`'s string case decodes (`hints_word`: in place, else `esc_eq` against `abbrev`)
  instead of looking at the first byte.
