# Lane ronsync31: the con-ron sync 7570e7d7 → 20a52eab, the lean4#17478 pin variant

Lane of 2026-12-29 (Opus), con-ron `7570e7d7 → 20a52eab` (6 commits: con-ron task #229),
con-leche `2899d8c1 → 80cb2127` (3 commits: con-leche task #700). Branch `ronsync31`, worktree
`_tmp/wt/ronsync31`. Neither revision was on GitHub when the lane ran: `bump-con-ron.sh` fetched both
from the local checkouts; `lakefile.toml` and `lake-manifest.json` name the GitHub URLs.

## What changed upstream

lean4#17478 reworked `WellFounded.Nat.fix`, so the gcd/land/lor/xor certificates of the nightly's
`Init` match no pin variant. con-leche #700 replaces the variant `pr-release-17298-9d42db6` (first in
`natOpPinSets`) by `nightly-2026-12-29`, with new certificate proofs for those four operations, and
renames `nightly-2026-12-12` (second) to `v4.38.0-rc2`, which differs only in its labels. Still six
variants, in the same positions; no checker code. con-ron #229 regenerates its pin text, re-cites
`#load_natop_pins` and renames a test; no checker code.

## What con-agua relied on

Only `pins.bin`: nothing of ours names a variant or a pin file, and the variant count is unchanged
(`PIN_VARIANTS = 6` in `scripts/asm_file.py` and `scripts/e2e.py`). `--no-code` does not apply,
since `pins.bin` changes. The report: 0 L items to re-check, 14 citations comment-only, no changed
twin definition; `provenance.py update` moved nothing and inserted no marker. The build passed on the
first try, no warning. `pins.bin` regenerated (6 variants, 3 450 982 bytes); `checker.s`, `main.c`
and `reasons.h` unchanged.

## Checks

* `scripts/gates.sh` (all 18 steps selected by the manifest change): 18 OK.
  `provenance.py check --strict`: 1866 citations, all exact at con-ron 20a52eab, con-leche 80cb2127.
  `make check` ok.
* `diff-e2e.py --refs` (con-ron 20a52eab built in `_tmp/ref/con-ron-20a5`, con-leche 80cb2127's
  tests): 882/882 agree (494 accepted, 388 not), REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0,
  kind differs 0.
* Census: 1958 proven, 15 not needed, of 1973 targets (as at ronsync30); 0 sorry; e2e cone 100.0 %.
* lean4 nightly-2026-12-29's `Init` (`leanexport Init`, 67 881 declarations): this branch accepts;
  master's `pins.bin` rejects at `Nat.lor` ("application type mismatch"; the stream up to the line
  before `Nat.lor` is accepted). con-ron 20a52eab accepts it too.

## Open points

* Push con-leche 80cb2127 and con-ron 20a52eab first, then PLAN.md step 5: `lake env true` in the
  main tree, the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-20a5`).
