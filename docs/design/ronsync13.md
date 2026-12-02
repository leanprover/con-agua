# Lane ronsync13: the con-ron sync 56d3c2f1 → df9311ae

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

* **D61 fixed** (§4). **D60 left open** with its cost (§4). **D62** recorded, accepted by ruling.
* `CHANGED` markers: all 131 reconciled. Most were helper moves (`usizeInBounds`, `usizeStep`,
  `lit1`–`lit10` moved from `Scan/Fast.lean` to `Scan/Scanner.lean`, text unchanged), the
  `parseExprEntryD`/`applyRecord` changes are pattern arity and the removed `blank` record, the
  scanner changes were ported in session 1 and are checked by the links that build.
  `provenance.py check --strict`: all exact (three citation ranges corrected).
* `vendor/README.md` bump line; OVERVIEW anchors (`overview-links.sh --update`); D28's row at the
  flagged driver; `con-ron/0002` refreshed (offsets only).
* Fixtures for the three corners: `tests/corners/` (`diff-e2e --tests tests/corners`; the script now
  skips the arena tarball when a test directory has none).

## 2. Open

Landing (gates, `--refs`, merge): see §5.

## 3. Choices made

* The slow paths' specs as one hypothesis (`EscOK`, `SkipOK`), not as `p.lookup` lists, so that
  the long positional hypothesis lists of the scanner specs grow by one argument each.
* An escaped `natVal` is payload `18` in the single pass (until D60 is fixed: `expr_node` aborts
  on it); the decision "digits between the quotes" is con-leche's fast path condition
  (`natFast`), so the link needs no fact about decoding.
* `hints_val`'s string case decodes (`hints_word`: in place, else `esc_eq` against `abbrev`)
  instead of looking at the first byte.
* `finishFrom`'s flag (`fin`) instead of a theorem `parseChunks [b] = parseBytes b`: the two differ
  only in the error tag of a last line that does not scan, which con-leche's lemmas no longer
  determine; every `FrontRunRef` theorem holds for both, the prelude uses `false`, the stream `true`.
* D61's `armStr` takes the scanner's name (`scan_string`, `scan_binder_info`, `scan_hints`); the
  record links over them are in `resW` form, with "an ok position is no code" lemmas per scanner
  (`scanBinderInfo_ok_nb`, `scanHints_ok_nb`, `scanQuotedNat_agree`), dispatched by the tactic
  `ok_nb` inside `key_value`.
* The corner fixtures live in con-agua (`tests/corners`), not upstream: small edits of con-leche
  fixtures, each verdict checked against con-leche f619b393's binary.

## 4. D60, D61, D62

* **D61 (fixed).** `spell_slow` answers a bad string's code; `binderInfo`'s arm (binder records,
  `smask` 1) and `hints`' (the `def` record, `smask` 18) are string arms; the line's `lam`,
  `forallE`, `natVal` keys are string keys (`lineStr`); in the single pass `sub_rec` passes a
  `binderInfo` code (`subSm` 1 for binders), `lrArmExpr` a binder's, `lrArmLit` both literals'.
  About 25 files touched, all within the D59 pattern. Fixtures (`tests/corners`): six bad strings
  (`binderInfo`, `hints`, `natVal` × not UTF-8, lone surrogate): con-leche 1, the checker 1 with
  con-leche's message.
* **D60 (open, cost reported).** The fix needs an L function decoding the escaped digits into the
  limb pool (`esc_next` + `nat_mad(top, n, 10, d)` + the carry limb, a copy of `nat_dec_chunks`'
  loop), its spec, its value against `decimalValue?` of `decN` (`NatDecLink`'s
  `madW_val`/`dec_step`/`decW_val` pattern, with `EscLink`'s walk of `esc_next` over `decN`),
  `ExprR`'s `natVal` case `18` carrying that relation (`FieldsExprLink`), `node_lit`'s arm in
  `ApplyExprRefine`, and the program tables (`exprProg`, `frontAllProg`, `frontFns`, the closures).
  Estimated ≈ 500 lines of new proof plus several full-build rounds: more than the rest of this
  sync, so by the brief's rule it is reported, not done. Fixtures: `natval_escaped_digits`
  (con-leche 0, the checker 3: INCOMPLETE in `diff-e2e --tests tests/corners`),
  `natval_escaped_wrong` (con-leche 1, the checker 3).
* **D62 (accepted by the maintainer's ruling, 2026-12-02).** `front_line` claims a bad string's
  reject only with a newline after the line. Fixtures: `last_line_bad_string_newline` (1, 1),
  `last_line_bad_string_no_newline` (con-leche 1, the checker 3).

## 5. Checks

* `scripts/lake build`: 5122 jobs, green. No `sorry` in the sync's diff, no new axiom (the axiom
  guards build).
* `asm_file.py`: `checker.s` regenerated twice (the sync, then D61); `pins.bin` unchanged; `check-asm` OK.
* `provenance.py check --strict`: all exact (1663 citations).
* `scripts/gates.sh --all`: 17 OK (after `con-ron/0002`'s refresh, two warnings fixed, 25 imports
  the shake gate found unused removed).
* `diff-e2e --tests` (con-leche f619b393's tests): 786/786 agree (452 accepted, 334 not), exit codes
  equal fixture by fixture, the six new fixtures included.
* `diff-e2e --refs` (con-ron df9311ae built in `_tmp/ref/con-ron-df93`, `con-ron-lean-twin`):
  786/786 agree, REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0.
* `diff-e2e --tests tests/corners`: 9 agree, 1 INCOMPLETE (`natval_escaped_digits`, D60).
