# Lane ronsync17: the con-ron sync 823dfc9b → f8771bc9

Lane of 2026-12-11 (Opus), con-ron `823dfc9b → f8771bc9` (131 commits: con-ron task 210),
con-leche `a13d9937 → 1b8e4fc3` (84 commits: con-leche tasks 656, 657, 662, 663, 664: lean4
PR 16917, byte array literals and UTF-8 string literals). Both on GitHub before the bump. Branch
`ronsync17`, worktree `_tmp/wt/ronsync17`; helpers `ronsync17-lit` (the interface), `-front`,
`-core`, `-gates` (the gates' L), `-byte`, `-byte2`, `-str`, `-str2`, `-str3`, `-oflist`,
`-oflist2`, `-rest`, `-wire`, `-shake`.

## 0. Footprint

`_tmp/bump-f8771bc9/report.{txt,md,json}`. con-ron: definitions 48 changed, 215 new, 11 removed;
types 5 changed, 3 new. con-leche: definitions 57 changed, 149 new, 9 removed; types 6 changed
(`Literal`, `NatOpPinSet`, `Key`, `ErrTag`, `ExprRec`, `Region`). L items to re-check: 104;
declarations of ours affected: 573 (371 theorems) in 220 files. Changed twin definitions no L
code cited: 421 (330 new). `pins/` moved (the pin dumps gained the `String`, `String.ofList`,
`Char.ofNat` entries, about 13 000 lines per variant). Toolchain unchanged (v4.36.0).

**The bump.** `bump-con-ron.sh f8771bc9` wrote the local checkout's path into the lakefile and
manifest although the revision was on GitHub; re-pinned by hand to the GitHub URL (lakefile,
manifest, the private package checkout's `origin`), then `--check` ok. Markers after the bump:
167 lines. First build layer failing: `LitRefine` (the new `Literal` arm), `StrLitExt`,
`KnotMono1` (removed twin functions), `DeclKindEnvOne`, `Scan/EscSpec`, `Scan/KeyLink` (the new
key).

## 1. What changed upstream (con-ron's DESIGN.md, `### Task #210`)

All executed checker code: the byte array literal (`Literal.byteArrayVal`, export key
`byteArrayVal`, lowercase hex pairs); a string literal means `String.ofByteArray` of its UTF-8
bytes; only a literal's field-0 projection reduces (`litProj?`; `reduceProjCore` pure;
`litMajorToCtor`, `projLitToCtor`, `isStrLit` and `defeqStuck`'s string arms gone; a literal
major goes through structure η); `ByteArray.size`, `getAsNat!`, `UInt8.ofNat` certified at
their installs (`checkByteOp`) and computed by `reduceNat`; the six UTF-8 certificates at
`String`'s install (`strGateBefore`) and the `String` structure gate (`strGateAfter`); the old
string rule inside lazy delta (`strOfListExpand`), with `String.ofList`/`Char.ofNat` certified at
their installs (`checkOfListGate`); `certifyNatEqs` → `certifyEqs` at a depth; `NatOpPinSet`
gains eight fields; 14 pin slots; the literal flags over 14 names; `pinFootprint`,
`justifiable`, `declinedAtDefinition` follow. The `.olean` parts (the reader's byte arrays, the
lossy re-read) do not apply: con-agua reads no `.olean` (D44).

## 2. The design of the byte array literal (interface, helper `ronsync17-lit`)

* **One buffer form for both literal kinds.** A `lit` record is (kind, pool offset, length,
  hash); kind 2 is `byteArrayVal`, a slice of one byte per pool word, the same form as a string
  literal's UTF-8 bytes (kind 1). New L functions `lit_match_bytes`, `lit_find_bytes`,
  `lit_push_bytes`, `intern_lit_bytes(o, l)` (schema `litBytesCS`); relation `ByteRec m t i b`
  (`sliceL … = bytesWords b`, `bytesWords b = b.data.toList.map UInt8.toUInt64`), the third arm
  of `RecRel`; `strWords s = bytesWords s.toUTF8` holds by `rfl` (`strWords_eq_bytesWords`).
* **`proj String 0` copies nothing (the maintainer's design point).** `lit_proj`'s string arm
  calls `intern_lit_bytes(o, l)` on the string node's own `(o, l)` (`LIT⟨t, x⟩.o`, `.l`). The
  refinement: `StrRec.bytes` (the string's slice reads as `bytesWords s.toUTF8`) and
  `intern_lit_bytes_of_str` (that call refines `internE (.lit (.byteArrayVal s.toUTF8))`; the
  tier side condition of a persistent intern from `RSlice.flag0`); the triple form
  `internLitBytes_of_str_refinesA`, used by `litProj_ok`. The cons table's key match compares the
  kind word, so a string and a byte array literal of the same bytes are two nodes on one slice,
  and an existing byte array literal of those bytes is found, not duplicated.
* **The byte operations read the slice in place**: `ByteRec.size` (the length word is
  `b.size`), `ByteRec.byte` (pool word `o + k` is `b[k]`).
* **The front** (helper `ronsync17-front`): the key `byteArrayVal` takes key code 8 (the codes
  from 8 up move by one); `esc_hex` validates the hex string (against con-leche's `hexValue?`
  of the decoded string); `node_lit_bytes` decodes the string into the pool, `hex_pack` packs the
  digit pairs in place (top set after the `l/2` bytes), and `intern_lit_bytes` interns the slice.
  A malformed hex string is exit 3, as con-leche. `main.c` parses no literal: unchanged.
* **Pins.** The 14 new slots are `PINS[73‥86]`. The frozen index's 14 literal names are
  `CTL[162‥175]`, the two thresholds moved from `CTL[172]/[173]` to `CTL[176]/[177]` (free words;
  internal layout, verdict-neutral; the `Tiers.lean` table, the compare blocks and the `CCTL`
  save slots follow). A pin-set record is 54 `EREC` words: 0‥39 unchanged, `String`'s and
  `String.ofList`'s pins at 40/41, the three proof lists' slices at 42‥47, the three literal
  type-pin lists at 48‥53, read in the twin's interning order by the existing ROM readers at
  shifted bases (`PinSetLitR`). None of the four pin variants contains a literal, so the ROM
  needs no literal reader. `pins.bin` 1 925 503 → 2 293 909 bytes.

## 3. The core (helper `ronsync17-core`)

`lit_proj`, `byte_lit_stored`, `proj_table_ok`, `str_table_ok`, `byte_table_ok`,
`const_e_zero`, `byte_lit_cons_spine`, `byte_lit_data`, `defn_lp_free_ty_is`, `arrow_consts`,
`list_char_ty`, `char_of_nat_ok`, `string_of_list_ok`, `of_list_on`, `str_of_list_expand`
(`LitProj.lean`), `reduce_nat_byte_size`, `reduce_nat_byte_get`; `reduce_proj_core` pure,
`prepare_major` without the literal conversions, `defeq_stuck` without the string arms,
`lazy_delta_step` with the old string rule, `infer_lit` over three kinds. Removed with their
proofs: `proj_lit_to_ctor`, `lit_major_to_ctor`, `is_str_lit`, `stuck_str`
(`DefEqStuckStr.lean`). `strTableOk_okR`/`byteTableOk_okR` state the guards at the pins and the
environment only (the `String` gate after the arm runs where `CoreS` is not available).

## 4. The declaration gates

L by helper `ronsync17-gates` (`DeclArmsByte.lean`, `DeclArmsStr.lean`, the `String` gates in
`DeclStep.lean`, the footprints in `Needs.lean`, `justify`); proofs split as con-ron's lanes:

* byte operations (`-byte`, `-byte2`): the builders, `const_e_zero` at `StageR`, the guards, the
  eight towers, `check_byte_op` (`cbo_ref`, `DeclByteGateT`);
* UTF-8 certificates and the `String` gates (`-str`, `-str2`, `-str3`): `str_gate_before`,
  `str_gate_after`, `cd_ref`; the statement builders (`DeclStrStmts`), the certificate check,
  the attempt and the variant loop (`cscp_ref`, `DeclStrCertC`);
* `String.ofList`/`Char.ofNat` and the definition arm (`-oflist`, `-oflist2`): `cdf_ref` over
  the four gates in upstream's order, `colg_ref`, `colgAt_ref` (`DeclOfList{T,Stmts,Loop,At}`);
* the type gates, the footprints, `justifiable`'s `String` arm, the lane's leftovers (`-rest`);
* the wiring at `checkerProg` (`-wire`): the program bundles, `jobG_of` over a `VerdictCtx`,
  `Checker/ByteClosedC.lean`.

Shape-only differences, noted at the functions (as con-ron's Rust does): `utf8_range_hyps`
unrolls the twin's recursion over the constant bounds (same interning order); `byte_op_reads`
pushes names (`needs_name`) instead of returning a list; `check_of_list_gate` reads the ROM pin
sets itself once the name matches. The gates' `utf8Valid` is the L function `cert_utf8_valid`
(the scanner has a `utf8_valid`).

## 5. Integration (lead)

* `Checker/Prog.lean` regenerated: 2150 functions (was 2024), 0 stubs; `checker.s`
  regenerated. The name trees and `ProgNrt` need `maxRecDepth 400000` at 2150 functions
  (`checker_prog.py` writes it, commented).
* **`scripts/core_fns.py` had rewritten nothing since ronsync15**: its pattern expected the
  list's `]` on a line of its own, the list had ended `"zero_push"]` since then, and `--check`
  passed vacuously. Fixed (both forms, an error on no match); `coreFns` regenerated (the new core
  functions were missing, which the kernel check `CoreErec` caught).
* The closure lists regenerated (`core_fns`, `loop_fns`, `leaf_fns`, `phaseb_fns`,
  `preloop_ws`, `nv_fns`); the hand-kept ones closed against the new program by a closure-gap
  script (`imFns` with the two `String` gates as roots, the ten arm lists, `declExtFns`,
  `frontFns`, `cdFns`, `kdFns`, `jwFns`, `cqCrsOnly`, `ndFns`).
* The modules that check every function of `checkerProg` in the kernel (`prog_all`) need
  `import all` of the three new modules defining L functions (`DeclArmsByte`, `DeclArmsStr`,
  `LitProj`); without it the kernel cannot unfold their bodies and the check fails although its
  predicate evaluates true.
* Folded back: the byte helper's copy `TwinOK.of_parts` lives in `TwinStep.lean` (`of_check` is
  its instance); `DeclByteTower` uses `IotaRelRef`'s view lemmas.

## 6. Checks (final tree)

* `scripts/gates.sh --all`: all steps OK (`links` after `overview-links.sh --update`: three
  anchors repointed to moved code, `buildStage_checker`'s anchor, stale on master, now on the
  theorem; `shake` after helper `ronsync17-shake`: 112 unused imports deleted, 12 the build needs
  allowlisted with their reasons). `provenance.py check --strict`: 1834
  citations, all exact at con-ron f8771bc9, con-leche 1b8e4fc3; no marker left (167 after the
  bump). `bump-con-ron.sh --check` ok.
* `scripts/lake build ConAgua`: green, no `sorry` in the sync's diff, no new axiom (the axiom
  guards of the end-to-end theorems unchanged).
* `diff-e2e --refs` (con-leche 1b8e4fc3's tests; con-ron f8771bc9 built in
  `_tmp/ref/con-ron-f877`, `con-ron-lean-twin` rebuilt): 847/847 agree (477 accepted, 370 not),
  REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0 (8 skipped, as before: the 7 `nat_size_limit_*`
  and `corner_rule_selfref_reduce`). The new fixtures (`byte_lits`, the malformed-hex ones,
  `byte_*`, `uint8_ofnat_nonstandard`, `str_lits`, `str_lit_bad_utf8`, `proj_lits`,
  `oflist_*`, `charofnat_nonstandard`, …) included. `tests/corners`: 9 agree, 1 INCOMPLETE
  (`natval_escaped_digits`, D60, as before).
* Cost (`instructions:u`, `Init` export `init435.ndjson`, `--jobs=1`, one run each, both
  accept): master 8e5f09a14 204 068 920 263, this branch 204 279 930 024 (+0.10 %). con-ron
  measured +0.24 % for the same change.
* Census: 1725/1741 targets proven (was 1575/1591), 0 sorry, e2e cone 100.0 %; the one `todo`
  and the 14 bad links are as before.

## 7. Open points

* No new deviation. `cd_ref` keeps an unused argument (`_hok`, three call sites, the shape of
  `hcs.ref`). `jfOwnNv` lists `sol_row_set`, `sol_tbl_set`, which `checkerProg` no longer has
  (as on master).
* After landing: `lake env true` in the main tree, the shared-cache refresh, the con-ron build
  copy to `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-f877`;
  PLAN.md step 5).
