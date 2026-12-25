# Lane ronsync28: the con-ron sync ac64d917 → 847cd469, con-leche's specification of the whole checker

Lane of 2026-12-25 (Opus), con-ron `ac64d917 → 847cd469` (13 commits: its task #225), con-leche
`f5224f94 → 3b185563` (107 commits: its tasks #690, #692, #693). Branch `ronsync28`, worktree
`_tmp/wt/ronsync28`. Neither revision was on GitHub when the lane ran: the two commits were fetched from
the local checkouts into the worktree's private package clones, `lakefile.toml` and `lake-manifest.json`
name the GitHub URLs, as in ronsync25 to ronsync27.

## 1. What changed upstream

* con-leche #690: a `Nat` literal over the maximum size is refused where it is taken for a constructor
  application (`refuseBigNat` in `litToCtorIfNat`), with the partial evaluation of loops and without. The
  rest of #690 is loop code (`whnfRuleLoop`, `isPendingLitOp`'s new argument), which con-agua does not run.
* con-leche #693: the pure checker is the whole specification: `checkDeclsPure cfg pins ds` checks a file,
  `checkChallengePure cfg pins dsS ds` a challenge with a solution. con-ron's Theorem 1 ends there
  (`stages_accept`, `stagesC_accept`), with one check phase at an optional solution (`CheckRun`, `RunTo`)
  in place of the fold's prefix and the `MixedRun`.
* con-ron's invariants (`CheckOK`, `FoldOK`, `CoreStep`, …) name the limit on the size of `Nat` numerals.
* Renames: `sameCvUpToLevels` → `sameStatement`, `copyB` → `copyOf`, `refinesB` → `refines`.
* `flags_state` is for modular workers only. No change in `pins/`, in the test expectations, or in the bignum
  algorithms (`ron/nat.rs`: citation comments).

The report: 19 L items to re-check, 76 citations moved, 334 comment-only, 27 markers (0 left).

## 2. L

* `lit_to_ctor_if_nat` asks `nat_size_refused` of the literal's limb count and fails with
  `R_THE_KERNEL_REFUSED`, con-ron's message, as `infer_lit` does. It is a verdict site now, so it left
  `nvFns`, and has one unified model with one refinement for both outcomes (`lcE`, `lc_ref`);
  `prepare_major_whnf` reads it through its run.
* The three renames, in L too (`same_statement`, `copy_of`, `refines`).

`checker.s` 5 888 900 → 5 888 714 bytes; `checkerProg` 2180 functions; `pins.bin`, `main.c` and `reasons.h`
unchanged.

No fixture reaches the new refusal at the default size (128 MiB): a file would need a literal of over 300
million digits, and a computed numeral of that size is refused where it is computed. con-leche's fixtures for
it run with `--max-nat-size=16`, which con-agua does not take. The refinement covers it.

## 3. The proofs

* The limit in con-ron's invariants is `ConAgua.lim`, con-leche's default, everywhere: con-agua has one
  configuration, and the pin relation says that the table holds it (`PinsCfg.max`). `StagesOut` has it as a
  field.
* **One pool.** `Arena/PoolJobs.lean` had the solution's (and the flat run's) induction over the jobs,
  `Arena/PoolJobsJ.lean`, `Checker/CmpThreadsPool.lean` and `Arena/C1Pool.lean` the challenge's, each for the
  sequential run and for the threads. There is one now, `PoolHyps` at an optional solution, as con-ron has:
  `pool_prefix`, `pool_twin`, `pool_twinE`, `seq_prefix`. The three other files are deleted, and
  `checkJobs`' callers in `Verdict/` and `Final/` ask `PoolHyps.foldOK` and `PoolHyps.job` instead of
  taking the parts.
* `JobSpec` is one statement for a job with a solution or without (`RecordSpec`, `SolAt`).

## 4. The final theorems

The four flat theorems say what they said; in con-leche's terms, an accept means now

    checkDeclsPure config.toCheckConfig pins (preparePrelude preC rc.decls).toList = .ok env

in place of `checkDeclsPure .verified (pureOps .verified) (allowAxioms := false) pins …`. This says more: the
size limit on `Nat` numerals is part of the specification.

The compared ones said only that the challenge has a model. `checkerFile_compare_model` and
`checkerFile_compare_threads_model` say now, as the flat ones do, what con-leche's specification accepts: both
files parse, `checkDeclsPure` accepts the solution, and `checkChallengePure` the challenge with the solution;
and the challenge has a model. The proof is `twinComparesAcceptsPooled_pure`, then con-leche's
`solution_model_exists`.

Their axioms are unchanged (`propext`, `Classical.choice`, `Quot.sound`).

## 5. Checks

* `scripts/gates.sh --all`: 17 OK (the build includes `@con-ron/ConRonBridge`). Failed first: `links` (the
  cited theorems changed), `shake` (13 imports it finds unused, all removed).
* `provenance.py check --strict`: 1866 citations, all exact at con-ron 847cd469, con-leche 3b185563.
  `bump-con-ron.sh --check` ok; `asm_file.py --check` ok (both parsers agree); `make check` ok.
* `diff-e2e.py --refs`, con-ron run with `--no-loop-partial-evaluation`: 874/874 agree (489 accepted, 385
  not), REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0, no reject/decline that differs from con-leche's; with
  `--jobs=4` 873/873. 43 runs skipped (options con-agua does not take). `tests/corners`: 47 of 48, the other one
  D60, as on master.
* Census: 1931 proven, 15 not needed, of 1946 targets; 0 sorry; e2e cone 100.0 %.
* Bignum: no algorithm changed in con-ron.
* Speed (`instructions:u`, one run each, sequential; con-ron with `--no-loop-partial-evaluation --jobs=1`):

  | input | master e70b48042 | this branch | con-ron |
  |---|---:|---:|---:|
  | Init (con-ron's export, 61 002 declarations) | 221.636 G | 221.639 G (+0.00 %) | 179.320 G |
  | `level_dup_chain` | 0.2921 G | 0.2921 G | 0.434 G |
  | `level_dag_tower` | 0.6534 G | 0.6534 G | 5.353 G |
  | `natmul_deep_major` | 22.648 G | 22.657 G (+0.04 %) | 18.108 G |
  | `eager_open_nat_control` | 14.914 G | 14.920 G (+0.04 %) | 12.076 G |
  | `strict_succ_counter` | 13.650 G | 13.658 G (+0.06 %) | 11.498 G |
  | `loop_pe` | 0.5032 G | 0.5032 G | 0.534 G |

  The arena's large reflection streams are not on this machine and were not measured.

## 6. Open points

* Push con-ron 847cd469 and con-leche 3b185563 first, then PLAN.md step 5: `lake env true` in the main tree,
  the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-847cd`). Until the push, a fresh
  clone cannot fetch the two pins, and CI cannot build; `make` and the checker need neither.
* The performance tables of OVERVIEW §3 are of 2026-11-10.
