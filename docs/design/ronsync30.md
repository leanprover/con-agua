# Lane ronsync30: the con-ron sync f8b538b9 → 7570e7d7, better rules for the loops, which con-agua does not run

Lane of 2026-12-27 (Opus), con-ron `f8b538b9 → 7570e7d7` (3 commits: its task #228), con-leche
`4c8bec92 → 2899d8c1` (25 commits: its tasks #697, #698, #699). Branch `ronsync30`, worktree
`_tmp/wt/ronsync30`. Neither revision was on GitHub when the lane ran: the two commits were fetched from
the local checkouts into the worktree's private package clones, `lakefile.toml` and `lake-manifest.json`
name the GitHub URLs, as in ronsync25 to ronsync29.

## 1. What changed upstream

* con-leche #698, #699, con-ron #228: the partial evaluation of loops only. A chain of projections is resolved
  without evaluating the pairs, a stuck recursor keeps its reduced major premise, an open `let` is
  reduced, and an argument that a rule leaves unevaluated is a marker. con-agua runs without all of this.
* con-leche #697: a test.
* In the functions that con-agua has too, one thing changed: the flag of `reduceNat`, `reduceNatByteSize`,
  `reduceNatByteGet` and `whnfArg` that says that the caller is a loop is named `spd`, before `hot`. L is their code
  at `false`. `coreKnot` differs only in its slot for a loop's own `whnf` (`whnfInMiss` for `whnfBodyIn`), which L does not have.
  With comments removed, con-ron's `CoreDefs`, `Monad`, `ExprOps`, `CheckerBase` and `Pins` are the same text as before.
* No change in `pins/` or in `crates/con-ron-core/src/ron/` (the bignum algorithms).

The report: 14 L items to re-check, 33 citations moved, 308 comment-only, 28 markers (0 left).

## 2. L and the proofs

No L function, no proof, no theorem statement and no deviation row changed: the library and con-ron's
Theorem 1 built at the new revision as they were. Two comments follow the renamed flag, and the citations
moved. `checker.s`, `pins.bin`, `main.c` and `reasons.h` are unchanged; the built `checker` differs in
its symbol table only.

## 3. Checks

* `scripts/gates.sh --all`: 17 OK (the build includes `@con-ron/ConRonBridge` and the axiom guards of the
  final theorems).
* `provenance.py check --strict`: 1866 citations, all exact at con-ron 7570e7d7, con-leche 2899d8c1.
  `bump-con-ron.sh --check` ok; `asm_file.py --check` ok (both parsers agree); `make check` ok.
* `diff-e2e.py --refs`, con-ron run with `--no-loop-partial-evaluation`: 882/882 agree (494 accepted, 388 not),
  REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0, no reject/decline that differs from con-leche's; with `--jobs=4`
  881/881. `tests/corners`: 47 of 48, the other one D60, as on master.
* con-leche's five new fixtures: `loop_rules` and `loop_markers` accepted, `loop_rules_bad`, `loop_markers_bad`
  and `loop_markers_bad_cast` rejected, each at under 0.5 G instructions, with one worker and with four.
* Census: 1958 proven, 15 not needed, of 1973 targets; 0 sorry; e2e cone 100.0 %. (25 more than at ronsync29:
  con-ron's new functions for the loops, which are reached only through `coreKnot`, and it is proven at our configuration.)
* Speed (`instructions:u`, one run each; con-ron with `--no-loop-partial-evaluation`; one worker but for
  `reachability`, which runs as on the arena with `--jobs=4`):

  | input | master 13528dda2 | this branch | con-ron |
  |---|---:|---:|---:|
  | Init (con-ron's export, 61 002 declarations) | 221.639 G | 221.639 G (−0.00 %) | 179.330 G |
  | `reachability` (the arena's file) | 108.435 G | 108.437 G (+0.00 %) | 83.183 G |
  | `grind-field-kernel-cancel` | 23.830 G | 23.830 G | 18.015 G |
  | `let-fold` | 8.229 G | 8.229 G | 7.274 G |
  | `magma-list-deep-n21` | 11.590 G | 11.590 G | 8.906 G |

## 4. Open points

* Push con-ron 7570e7d7 and con-leche 2899d8c1 first, then PLAN.md step 5: `lake env true` in the main tree,
  the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-7570`). Until the push, a fresh
  clone cannot fetch the two pins, and CI cannot build; `make` and the checker need neither.
* The performance tables of OVERVIEW §3 are of 2026-11-10.
