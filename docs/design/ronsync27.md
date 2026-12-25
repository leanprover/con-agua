# Lane ronsync27: the con-ron sync 204009c7 → ac64d917, one configuration, the undeclared `sorryAx`

Lane of 2026-12-25 (Opus), con-ron `204009c7 → ac64d917` (55 commits: its tasks #223, #224),
con-leche `2605918c → f5224f94` (188 commits: its tasks #666, #682–#691). Branch `ronsync27`,
worktree `_tmp/wt/ronsync27`. Neither revision was on GitHub when the lane ran: the two commits were
fetched from the local checkouts into the worktree's private package clones, `lakefile.toml` and
`lake-manifest.json` name the GitHub URLs, as in ronsync25 and ronsync26.

## 1. What changed upstream

* con-leche #682, #691 (con-ron #224): **partial evaluation of loops**, on by default,
  `--[no-]loop-partial-evaluation`. The twin's core got loop tables, a second function family and
  arguments that say who calls (`reduceNat`'s `hot`, `betaPeel`'s `opn`).
* con-leche #683, #688: **`--allow-axioms`**, off by default; the pin table keeps the configuration
  (`internAllPins pins cfg`), and the theorems of the fold and the pool take `allowAxioms`.
* con-leche #684, #687 (con-ron #223): the cached core without fuel; no effect on our statements.
* con-leche #689: a recursor with two rules has no proof as a major premise (`rulesNeverZero`).
* con-ron: a use of `sorryAx` that nothing declares is a reject; the prelude's records are checked
  against the names the checker knows (`allBuiltin`); `annIdent*` lost their environment argument;
  `justifiable` uses `computedName`.
* No change in `pins/` (six variants) or in the bignum algorithms (`ron/nat.rs`: citation comments).

The report: 53 L items to re-check, 108 citations moved, 474 comment-only, 87 markers inserted (0 left).

## 2. One configuration

Maintainer's ruling (2026-12-24): con-agua has one configuration, for now without the partial
evaluation of loops, and allows no axioms; no command line options. `ConAgua/Config.lean`:
`ConAgua.config`. The final statements run con-ron's pipeline at it (`internAllPins pins config`);
their corollaries give con-leche's `checkDeclsPure .verified … (allowAxioms := false)`, as before.

**The twin's loop code** needs no L code. `internAllPins` writes the configuration to the pin table, so
the pin relation of every stage after it says `loopPartialEval = false`, `allowAxioms = false`
(`PinsCfg` in `PinsC`, `PinsFullC`), and `Arena/ConfigRun.lean` has one lemma per place where the twin
asks: `markHyps_off` (the ι step records nothing), `whnfTop_off` (`whnf`'s body is the plain one),
`allowAxiomsM_off`; `whnfArg_false` and `instRevRangeAt_false` hold by `rfl`. The proofs of `iota_rec_at`,
the knot, the axiom arm and `decl_constants` use them where the twin branches; L's code for these
functions did not change. The monotonicity proof of the knot (`KnotMono`) carries the switch as a
hypothesis: it is proved, and needed, with the loops off. Before `internAllPins` the pin table has the
twin's default (loops on), which no stage there reads.

## 3. The undeclared `sorryAx`

Before the sync con-agua accepted two compared challenges whose holes use an undeclared `sorryAx`
(`sorry_value_undeclared`, `sorry_value_late` against `sorry_value_s`) and declined the flat ones; it
rejects them all now, as con-ron.

con-ron asks at a record whose check declined (`checkFailure`, `undeclaredAt`), and of a challenge once,
after its preparation (`firstUndeclaredSorry`). L asks once per prepared stream, before any check
(`Checker/SorryUse.lean` `undeclared_sorry`, deviation D65): a job reports a failure as an abort code,
which the harness prints, so there is no place to turn a decline into a reject afterwards. The walk over
a record's constants is the ground hoist's (`hoist_deps_of`) at a name index that holds `sorryAx` alone.

With the exact look at every record the whole sync cost 1.6 % on Init (`sorryAx` is declared late in
the export). So where
con-ron asks only at a decline, records are passed over whose type and value were interned before the
first `sorryAx` constant (`sorry_lines`, `sorry_early`), and the whole sync costs 0.11 %. Nothing is claimed
about a record passed over, and nothing needs to be: the verdict theorems speak about rejects. On the
challenge (`undeclared_sorry(0)`) nothing is passed over, and the refinement holds in both directions
(`uSorry_ref`), since the accept theorem needs that the look found nothing.

`TwinVerdict [b] 1` now has a second case, `TwinUndeclaredSorry [b]`: the stages up to the preparation
ran and `undeclaredAt` holds at some record. `TwinCompareStagesFail` has the same case for the solution;
the challenge's look is a stage of `twinCompareRun`. Modes 6 and 7 of the compared run could not reject
before and can now (`cmpV_a67`).

## 4. Other changes in L

* `rules_never_zero`: `false` unless the recursor has exactly one rule (#689).
* `builtin_prelude` ends with `all_builtin`: aborts (class 0) unless every prelude record declares a name
  the checker knows.
* `ann_ident_body`, `ann_ident_val` lose an argument; `name_missing`, `ann_witness` deleted.
* Two messages follow con-ron's (`reasons.tsv`), two are new.

`checker.s` 5 877 608 → 5 888 900 bytes; `checkerProg` 2180 functions; `pins.bin` unchanged; `main.c`
changed in a comment only.

## 5. Checks

* `scripts/gates.sh --all`: 17 OK (the build includes `@con-ron/ConRonBridge`). Failed first: `warnings`
  (a module outside the default targets not rebuilt), `shake` (14 new imports it finds unused: 11
  removed, 3 needed and allowlisted), `leaf-fns` (stale: the lists must be regenerated to a fixed point).
* `provenance.py check --strict`: 1865 citations, all exact at con-ron ac64d917, con-leche f5224f94.
  `bump-con-ron.sh --check` ok; `asm_file.py --check` ok (both parsers agree); `make check` ok.
* `diff-e2e.py --refs`, con-ron run with `--no-loop-partial-evaluation`: 874/874 agree (489 accepted, 385
  not), REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0, no reject/decline that differs from con-leche's;
  with `--jobs=4` 873/873. 43 runs skipped: 36 with `--allow-axioms`, 7 with `--max-nat-size`.
  `corner_rule_selfref_reduce`, which con-leche pins at `--jobs=1`, was skipped too until now; the script
  runs it sequentially.
  `tests/corners`: 47 of 48, the other one D60, as on master.
* Census: 1927 proven, 15 not needed, of 1942 targets; 0 sorry; e2e cone 100.0 %. The final theorems'
  axioms are unchanged (`propext`, `Classical.choice`, `Quot.sound`).
* Bignum: no algorithm changed in con-ron (`ron/nat.rs` in citation comments only).
* Speed (`instructions:u`, one run each, sequential; con-ron with `--no-loop-partial-evaluation --jobs=1`):

  | input | master d86aeec2a | this branch | con-ron |
  |---|---:|---:|---:|
  | Init (con-ron's export, 61 002 declarations) | 221.390 G | 221.636 G (+0.11 %) | 179.262 G |
  | `level_dup_chain` | 0.2921 G | 0.2921 G | 0.434 G |
  | `level_dag_tower` | 0.6534 G | 0.6534 G | 5.353 G |
  | `natmul_deep_major` | 22.729 G | 22.648 G (−0.36 %) | 17.936 G |
  | `eager_open_nat_control` | 14.975 G | 14.914 G (−0.41 %) | 11.947 G |
  | `strict_succ_counter` | 13.772 G | 13.650 G (−0.88 %) | 11.326 G |
  | `loop_pe` | 0.5030 G | 0.5032 G (+0.04 %) | 0.534 G |

  The arena's large reflection streams (`grind-ring-5` and the like) are not on this machine and were not
  measured.

## 6. Open points

* Push con-ron ac64d917 and con-leche f5224f94 first, then PLAN.md step 5: `lake env true` in the main
  tree, the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-ac64d`). Until the push, a
  fresh clone cannot fetch the two pins, and CI cannot build; `make` and the checker need neither.
* README.md does not say that con-agua has no partial evaluation of loops, so that a proof by reflection
  can take longer than in con-leche and con-ron at their default (the maintainer's text; reported).
* The performance tables of OVERVIEW §3 are of 2026-11-10; `perf-overview.py` runs con-ron with
  `--no-loop-partial-evaluation` from now on.
