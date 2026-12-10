# Lane ronsync16: the con-ron sync 27711c4d → 823dfc9b

Lane of 2026-12-10 (Opus), con-ron `27711c4d → 823dfc9b` (7 commits: task #209), con-leche
`0cc8c865 → a13d9937` (4 commits: task #661). Both were local only (fetched from `~/p/con-ron`,
`~/p/con-leche`), not pushed. Branch `ronsync16`, worktree `_tmp/wt/ronsync16`; no helpers.

## 0. Footprint

`_tmp/bump-823dfc9b/report.{txt,md,json}`. con-leche: definitions 1 changed (`readNatAt`), 1 new
(`readNatDC`), 1 removed (`readNat`); con-ron: no definition of the twin changed (its task #209
moves the Rust `Key`, `key_code`, `key_beq`, `key_of_string` from `scan_records` to
`scan_scanner`, so only generated names and proofs move). L items to re-check: **2**
(`readNat`, citing `readNatAt`; `natDec`, citing the removed `readNat`); 144 citations moved,
4 comment-only. Declarations of ours affected: 38 (27 theorems) in 18 files, all through
`readNat`'s name; of them only `natValR_decN` needed a change. `pins/` and the test expectations
did not move. Toolchain unchanged (v4.36.0).

**The bump.** As in ronsync15 (§0 there): the first run failed in `lake update` on the unpushed
con-leche a13d9937; `git fetch --refetch ~/p/con-leche a13d9937…` into the worktree's private
`.lake/packages/con-leche`, `lakefile.toml` reset, then the bump again. Markers after the bump:
3 lines in 2 files (`Front/Fields.lean` `readNat`, `Front/NatDec.lean` `natDec`). Build after
the bump: only the six modules importing con-leche's moved scanner proofs (`ChunkBridge`,
`FieldsDeclLink`, `Scan/{Link,LitLink,SkipLink,ValuesLink}`), and with them everything above.

**The pin.** As in ronsync15: the lakefile and manifest name con-ron by its GitHub URL at
823dfc9b (con-leche a13d9937 through con-ron's manifest), the private package checkout's
`origin` set to that URL. **con-ron 823dfc9b and con-leche a13d9937 must be pushed** before the
main tree's `.lake/packages` can follow (PLAN.md, "Bumping the twin", step 5).

## 1. What changed upstream, and what con-agua mirrors

* **con-leche task #661**: the line scanner's specification is reshaped declaratively
  (`decodeLine : Json → Option LineRec`, string-keyed fields with an `optional` flag,
  `DecodeErr` deleted; `Key`, `keyTable`, `Key.ofString` move from `Scan/Records.lean` to
  `Scan/Scanner.lean`); the proof modules move (`Verify/Scan/X` → `Verify/Scan/Proof/X`,
  `ConLeche.Json.Parse{,Correct}` → `Verify/Scan/Proof/JsonParse{,Correct}`, `Schema` →
  `Spec/Schema`). The accepted language is unchanged. Our proofs cite the scanner itself
  (`scanLineFwd_spec` and the leaves), not the specification's decoder, so only the imports
  move (`Verify.Scan.{Kit,Scalars,Objects}` → `Verify.Scan.Proof.*`).
* **The one executed change** (https://github.com/leanprover/lean4/issues/17104):
  `readNatAt` reads a run of more than 18 digits by `readNatDC` (halves joined by `Nat`
  multiplication) instead of the digit-by-digit `readNat`. L needs no change: `read_nat`
  answers `NONE` past 18 digits (its callers' numbers are short), and a long `natVal` goes to
  `nat_dec`, whose `nat_dec_big` already halves (con-ron's `from_decimal`, `19 · 2^t` digit
  splits). `natDec` cites `readNatDC` where it cited `readNat`; both markers are gone.
* **con-ron task #209**: no executed Rust changed; con-ron's own proofs rename
  `readNat_eq`/`readNatAt_eq_readNat` (to `natRun_eq`/`readNatAt_eq_natRun`). con-agua names
  none of them.

## 2. Proofs

* `NatDecLink.lean`: `natValR_decN` (`@[refines_part readNatAt]`) reads the long branch by the
  new `readNatDC_decN` (`readNatDC b i n = decN b.data i.toNat n` on `n` digits in the buffer:
  `readNatDC`'s functional induction, `readNat64_decN` on a short run, `decN_append` on the
  halves). `skipDigits_readNat` loses its `readNat` half and is `skipDigits_digits`.
* No `sorry`, no `axiom`, no raised limit in the sync's diff.

## 3. Deviations

D60 and D62 concern the scanner; both still read correctly at a13d9937: `scanQuotedNat`,
`scanString`, `decimalValue?` (D60) and `scanLineFwd_spec`, `parseChunks_toOption_parseBytes`,
`chunkFinish`, `applyFinalLine` (D62) keep their names and meaning (`scanLineFwd_spec` now in
`Verify/Scan/Proof/Line.lean`; neither row cites a path). No new deviation.

## 4. Checks (final tree)

* `scripts/gates.sh --all`: 17/17 OK (`links` after `overview-links.sh --update`: the
  lakefile's con-ron rev line). `provenance.py check --strict`: 1695 citations, all exact at
  con-ron 823dfc9b, con-leche a13d9937; no marker left (3 after the bump).
  `bump-con-ron.sh --check` OK (§0's pin).
* `checker.s`, `pins.bin` and `main.c` are byte-identical to master's (no L function changed;
  `checker_prog --check` current), so the shipped binary is unchanged: no cost measurement.
* `diff-e2e --refs` (con-leche a13d9937's tests; con-ron 823dfc9b built in
  `_tmp/ref/con-ron-823d`, `con-ron-lean-twin` rebuilt): 830/830 agree (469 accepted, 361 not),
  REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0 (8 skipped: the 7
  `nat_size_limit_*` and `corner_rule_selfref_reduce`, run upstream with options the checker
  does not take). `tests/corners`: 9 agree, 1 INCOMPLETE
  (`natval_escaped_digits`, D60, as before).
* Census: 1575/1591 targets proven (as before; `readNatDC` is a target in `readNat`'s place,
  covered through `natDec`), 0 sorry, e2e cone 100.0 %; the one `todo` and the 14 bad links are
  as before.

## 5. Open points

* After the maintainer pushes con-leche a13d9937 and con-ron 823dfc9b: `lake env true` in the
  main tree, the shared-cache refresh and the con-ron build copy (PLAN.md step 5;
  `_tmp/ref/con-ron-823d/target/release/con-ron`). The pin already names GitHub.
* `bump-con-ron.sh` still does not fetch an unpushed con-leche into the package checkout
  (ronsync14 §10), and with an unpushed con-ron the lane re-pins by hand (§0).
