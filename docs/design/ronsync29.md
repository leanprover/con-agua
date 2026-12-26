# Lane ronsync29: the con-ron sync 3b74be90 → f8b538b9, a lift by 0 is the term itself

Lane of 2026-12-26 (Opus), con-ron `3b74be90 → f8b538b9` (8 commits: its tasks #226, #227), con-leche
`542178dc → 4c8bec92` (9 commits: its tasks #694, #695, #696). Branch `ronsync29`, worktree
`_tmp/wt/ronsync29`. Neither revision was on GitHub when the lane ran: the two commits were fetched from
the local checkouts into the worktree's private package clones, `lakefile.toml` and `lake-manifest.json`
name the GitHub URLs, as in ronsync25 to ronsync28.

## 1. What changed upstream

* con-leche #694, #696: the partial evaluation of loops only (a loop's calls to the plain core keep the
  loops' tables; a specialised rule is normalised at its second firing). con-agua runs without it.
* con-leche #695: a substitution at open values keeps their sharing. Equal terms are one handle in con-ron and
  here, so there was nothing to repair. con-ron took over one branch: `liftLooseBVarsFast` returns the term
  at once when the amount is 0.
* con-ron #226: its threads have a stack of 3 GiB (1 GiB before), for definitional equality through a million
  nested applications.
* No change in `pins/` or in `crates/con-ron-core/src/ron/` (the bignum algorithms).

The report: 9 L items to re-check, 66 citations moved, 239 comment-only, 17 markers (0 left).

## 2. L and the proofs

* `lift_entry` starts with `if k == 0 { return h }`. Its model has one arm more; `liftEntryW_correct`,
  `liftEntryW_frame`, `keeps_liftFast` and `keeps_liftFast_i1` have the case. `IotaFrameLift` and the
  callers did not change.
* `markHyps` takes the constructor too: `markHyps_off`, its monotonicity lemma and `iotaRecReductT` follow. The
  L code of the ι step did not change.
* No other L function, no theorem statement above these, no deviation row changed.

`checker.s` 5 888 714 → 5 888 866 bytes (`lift_entry` only); `checkerProg` 2180 functions; `pins.bin`, `main.c`
and `reasons.h` unchanged.

## 3. The stack

con-ron's new fixture `deep_congruence` (800 000 nested applications, compared argument by argument) is accepted,
at `--jobs=1` and `--jobs=4`, before the sync and after it. It touches 342 MiB of the L stack (1 GiB, slot 1 of
each region), about 450 bytes a level; counted from the pages present in `/proc/PID/pagemap`. With 4 jobs it is the
one thread that has the theorem. By this figure the stack holds about 2.4 million levels. Nothing was changed.

## 4. Checks

* `scripts/gates.sh --all`: 17 OK (the build includes `@con-ron/ConRonBridge` and the axiom guards of the
  final theorems). Failed first: `links`, run alone before its expectations followed the new pin.
* `provenance.py check --strict`: 1866 citations, all exact at con-ron f8b538b9, con-leche 4c8bec92.
  `bump-con-ron.sh --check` ok; `asm_file.py --check` ok (both parsers agree); `make check` ok.
* `diff-e2e.py --refs`, con-ron run with `--no-loop-partial-evaluation`: 877/877 agree (492 accepted, 385 not),
  REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0, no reject/decline that differs from con-leche's; with `--jobs=4`
  876/876. 43 runs skipped (options con-agua does not take). `tests/corners`: 47 of 48, the other one D60, as
  on master.
* con-leche's three new fixtures have short time limits meant for the partial evaluation of loops; con-agua is
  far below them: `loop_exit_once` 0.05 s (limit 2 s), `loop_open_subst` 0.04 s (5 s), `loop_outside` 0.13 s (10 s).
* Census: 1933 proven, 15 not needed, of 1948 targets; 0 sorry; e2e cone 100.0 %.
* Bignum: no algorithm changed in con-ron.
* Speed (`instructions:u`, one run each, sequential; con-ron with `--no-loop-partial-evaluation --jobs=1`):

  | input | master 2aa0cf7e5 | this branch | con-ron |
  |---|---:|---:|---:|
  | Init (con-ron's export, 61 002 declarations) | 221.639 G | 221.639 G (−0.00 %) | 179.327 G |
  | `level_dup_chain` | 0.2921 G | 0.2921 G | 0.434 G |
  | `level_dag_tower` | 0.6534 G | 0.6534 G | 5.353 G |
  | `natmul_deep_major` | 22.657 G | 22.657 G | 18.109 G |
  | `eager_open_nat_control` | 14.920 G | 14.920 G | 12.076 G |
  | `strict_succ_counter` | 13.658 G | 13.658 G | 11.499 G |
  | `loop_pe` | 0.5032 G | 0.5032 G | 0.534 G |
  | `loop_exit_once` | 0.6574 G | 0.6574 G | 0.663 G |
  | `loop_open_subst` | 0.4952 G | 0.4952 G | 0.534 G |
  | `loop_outside` | 1.682 G | 1.682 G | 1.553 G |
  | `deep_congruence` | 34.025 G | 34.025 G | 32.238 G |

  The arena's large reflection streams are not on this machine and were not measured.

## 5. Open points

* Push con-ron f8b538b9 and con-leche 4c8bec92 first, then PLAN.md step 5: `lake env true` in the main tree,
  the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-f8b5`). Until the push, a fresh
  clone cannot fetch the two pins, and CI cannot build; `make` and the checker need neither.
* The performance tables of OVERVIEW §3 are of 2026-11-10.
