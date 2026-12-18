# Lane ronsync26: the con-ron sync 9cadf631 → 204009c7, the lean4#17144/#17212 pin variant

Lane of 2026-12-18 (Opus), con-ron `9cadf631 → 204009c7` (5 commits: con-ron task #222),
con-leche `4b413316 → 2605918c` (1 commit: con-leche task #681). Branch `ronsync26`, worktree
`_tmp/wt/ronsync26`. Neither revision was on GitHub when the lane ran: as in ronsync25,
`bump-con-ron.sh` set the local con-ron path and stopped at `lake update`; the two commits were
fetched from the local checkouts into the worktree's private package clones and `lakefile.toml`
put back to the GitHub URL by hand before `lake update`, then the script's remaining steps (census
of the Rust, `provenance.py update --old 9cadf631`, the build) run by hand.

## What changed upstream

lean4#17144 renamed `Nat.le`/`Nat.lt` to `Nat.LE`/`Nat.LT` and lean4#17212 reworked the
well-founded relations, so lean4 master's `Nat.div`/`Nat.mod` match no pin variant (lean4's
scheduled CI declined at `Nat.mod` in `pkg/con-ron` and `check-paranoid`). con-leche #681 adds
the variant of `pr-release-17298-9d42db6` (lean4 master d8cb78b21's `Init`), first in
`natOpPinSets`, and widens its generator's stream-prefix allowlists; no checker code. con-ron #222
regenerates its pin text (six variants) and re-cites `#load_natop_pins`; no checker code.

## What con-agua relied on

The variant count. The report: 0 L items to re-check, 14 citations comment-only (their line
ranges unchanged), no changed twin definition. The edits: `PIN_VARIANTS` 5 → 6
(`scripts/asm_file.py`, `scripts/e2e.py`) and the comments that name it (`main.c`, the
`asm_file.py` docstring, OVERVIEW's `romgen pins.bin` line, which still said 4);
`pins.bin` regenerated (6 variants, 3 445 537 bytes); `checker.s` unchanged;
`scripts/overview-links-expected.txt` (the `rev` line of `lakefile.toml`, the docstring).
The build (`ConAgua`, `ConAguaAsm`, `@con-ron/ConRonBridge`) passed on the first try, no error,
no warning.

## Checks

* `scripts/gates.sh --all` (`CON_RON` the 204009c7 build in `_tmp/ref/con-ron-2040`): 17 OK.
  `provenance.py check --strict`: 1854 citations, all exact at con-ron 204009c7, con-leche
  2605918c. `bump-con-ron.sh --check` ok, `asm_file.py` (both parsers agree, `checker.s` up to
  date), `make check` ok.
* `diff-e2e --refs` (con-leche 2605918c's tests): 847/847 agree (484 accepted, 363 not), REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0. No verdict changes.
* Census: 1734/1750 targets proven (as before), 0 sorry, e2e cone 100.0 %.
* lean4 master's `Init` (`leanexport Init` on pr-release-17298-9d42db6, 67 148 declarations):
  accepted; master's `pins.bin` declines it ("no pin variant matched").
* Init (con-ron's export, 61 002 declarations; `--jobs=1`, `instructions:u`, one run, accept): the
  same `checker.s` with master's `pins.bin` 220 732 789 123, this branch 221 391 557 321 (+0.30 %,
  the sixth variant decoded at startup).

## Open points

* Push con-ron 204009c7 and con-leche 2605918c, then PLAN.md step 5: `lake env true` in the main
  tree, the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-2040`).
