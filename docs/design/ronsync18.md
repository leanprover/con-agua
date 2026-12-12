# Lane ronsync18: the con-ron sync f8771bc9 → 3824c0c8

Lane of 2026-12-11 (Opus), con-ron `f8771bc9 → 3824c0c8` (12 commits: con-ron tasks 211, 212),
con-leche `1b8e4fc3 → ae06c0a0` (4 commits: con-leche tasks 665, 667). Branch `ronsync18`,
worktree `_tmp/wt/ronsync18`; no helpers.

## 0. Footprint

`_tmp/bump-3824c0c8/report.{txt,md,json}`. con-ron: definitions 2 changed, theorems 1 changed;
con-leche: definitions 13 changed, 2 new; types 1 changed (`Olean.Seg`). L items to re-check:
**1** (`frontRun`, citing `scanErrToError`); declarations of ours affected: 22 (5 theorems) in 19
files, all but `frontRun`'s through a name collision with the `.olean` reader's `Part.ofBytes`
(`L.Mem.ofBytes`). The other changed definitions are the `.olean` reader's (con-leche task #665,
format 5): con-agua reads no `.olean` (D44). `pins/` did not move; the test expectations did (the
three malformed-hex fixtures). Toolchain unchanged (v4.36.0).

**The bump.** con-ron 3824c0c8 was not yet on GitHub: `bump-con-ron.sh 3824c0c8` took it from
the local checkout (lakefile naming `/home/joachim/p/con-ron`); built green, census unchanged. One
marker (`frontRun`). Bumped again once the commit was on GitHub (2026-12-12): lakefile and manifest
name `https://github.com/leanprover/con-ron` at 3824c0c8, `--check` ok, build green.

## 1. What changed upstream

* **con-leche task #667 / con-ron task #212** (executed): a `byteArrayVal` literal that is not
  pairs of lowercase hexadecimal digits (con-leche's scan tag `badByteArrayVal`) is a reject
  (exit 1, `scanErrToError` → `.invalid`), no longer malformed input (exit 3). The fixtures
  `byte_lit_upper_hex`, `byte_lit_odd_hex`, `byte_lit_nonhex` expect 1.
* **con-leche task #665 / con-ron task #211**: `.olean` format 5; not applicable (D44).

## 2. The port: a third code above every position

The scanners already carry the two rejecting tags of a string that is no `String` as codes above
every position (D59: `badUtf8W` = 2^64−1, `badSurW` = 2^64−2), passed up from `scan_string`
through the records and the line to `front_line`, where `front_run` aborts with a reject. The hex
failure joins them the same way:

* `badHexW` = 2^64−3 (`Scan/Common.lean`); `IsBad w` is `badHexW ≤ w` (was `badSurW ≤ w`),
  `isBad_iff` lists three codes. Every L threshold that passes a code up (`18446744073709551614
  <=`) is now `18446744073709551613 <=`, in `Scan/{Line,Records,Values,Skip}.lean`,
  `Front/{Line,LineRec,FieldsDecl}.lean` and their models (the uniform threshold keeps every
  `IsBad` proof as it was; `scan_string` itself still answers only the two string codes).
* `spell_slow(i, 3)` (con-leche's `scanQuotedHex`) answers `badHexW` where `esc_hex` rejects the
  text (was `0`). `errW .badByteArrayVal = badHexW` (`Scan/WordLink.lean`), so `ResAgree`, and
  with it the line's and `line_rec`'s refinements, carry the new code unchanged.
* `front_run`'s loop: `ok == 2` with `nx == 2^64−3` aborts with the new reason
  `R_MALFORMED_BYTEARRAYVAL` (reject, "malformed byteArrayVal literal", appended to
  `scripts/reasons.tsv`).
* Proofs: `spellSlow_link` takes the failure word `z` (`0`, or `badHexW` at kind 3) and its case
  hypothesis only where `scan_string` succeeded (`spellSlowN_cases` for kinds ≠ 3,
  `spellSlowN_cases3`); `spellSlow_T3` is stated against `badHexW`; `loop_ref` splits the third
  abort arm; `finishFrom_scanBad` was already stated over `errW ≠ 0` and needed no change. The
  `IsBad` grind/unfold sets gained `badHexW`.
* `checker.s` regenerated.

## 3. Deviations

None new. D59 names the third code; D62 (a rejecting value on a last line with no newline is
exit 3) now also covers the byte array literal.

## 4. Checks (final tree)

* `scripts/gates.sh` (every step: `links` after `overview-links.sh --update`, whose changes are the
  lakefile's pin and the D59/D62 rows of `docs/deviations.md`, cited as a whole file; `twin` after
  the GitHub bump): all OK. `provenance.py check --strict`: 1834 citations, all exact at con-ron
  3824c0c8, con-leche ae06c0a0; no marker left (1 after the bump). `bump-con-ron.sh --check` ok.
* `scripts/lake build ConAgua` and `ConRonBridge`: green, no warning, no `sorry` in the sync's
  diff, no new axiom.
* `diff-e2e --refs` (con-leche ae06c0a0's tests; con-ron 3824c0c8 built in `_tmp/ref/con-ron-3824`,
  `con-ron-lean-twin` rebuilt): 847/847 agree (477 accepted, 370 not), kind differs 0, REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0 (8 skipped, as before). `byte_lit_upper_hex`,
  `byte_lit_odd_hex`, `byte_lit_nonhex`: exit 1 ("rejected: malformed byteArrayVal literal").
  `tests/corners`: 9 agree, 1 INCOMPLETE (`natval_escaped_digits`, D60, as before).
* Census: 1725/1741 targets proven, 0 sorry, e2e cone 100.0 % (unchanged).

## 5. Open points

* None. After landing: `lake env true` in the main tree, the shared-cache refresh, the con-ron
  build copy to `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-3824`;
  PLAN.md step 5).
