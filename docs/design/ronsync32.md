# Lane ronsync32: the con-ron sync 20a52eab → c404593b, a definition's application unfolded with its β steps at once

Lane of 2027-01-01 (Opus), con-ron `20a52eab → c404593b` (10 commits: con-ron task #230), con-leche
`80cb2127 → 1de69fb3` (4 commits: con-leche task #703). Branch `ronsync32`, worktree
`_tmp/wt/ronsync32`. Neither revision was on GitHub when the lane ran: `bump-con-ron.sh` fetched both
from the local checkouts; `lakefile.toml` and `lake-manifest.json` name the GitHub URLs.

## 1. What changed upstream

con-leche #703 (official's `unfold_app`, lean4#17724/#17725): a definition applied to `m` arguments
whose value has `k` leading λs is unfolded with the β steps at `j = min k m` of them in one
substitution, into the value's body under those `j` λs with the levels instantiated in that body only
(`constBodyAt`, a new per-declaration cache keyed by `(name, levels, j)`), applied to the other
`m − j` arguments. Without a β step the value is applied to the spine as before, and β-reduced at its
head where the value is itself an application (`headRedex`). con-ron #230 ported it:
`unfoldDefinition fe opn e` (`opn`: inside a loop's rule, where an open prefix keeps the plain
unfolding), the new `unfoldDefinitionAt`, `headBeta`, `headRedex`, `prefixOpen`, `constBodyAt`,
`lamsUpto`, and `Caches.constBodyC`. Two new con-leche fixtures: `proj_pair_fields` (accept) and
`proj_applied_then_bare` (124 under 10 s).

The report: 12 L items to re-check (10 citations changed, 4 through a changed helper), 300 citations
moved, 182 comment-only; 18 changed twin definitions nothing cited (11 new).

## 2. L and the proofs

* **The cache.** `constBodyC` is a memo of the library at array 107 (`CBM`, `cbSch`, stamps `CTL`
  114/115), key `(n, us ||| j << 32)` (`cbKey`; a count from `2 ^ 32` on aborts, a fixed capacity:
  the count is at most the number of arguments on the stack). It is the twelfth memo of
  `CoreRM` (`cb`, the last field), cleared by `flush_caches` after `cv_clear` (`flushClears`,
  `FlushOK`, `coreSchs`, `flushCtl`), zero in a fresh worker (`parOwned`, `freshZ`), kept by the
  phase boundary (`KeepNF.coreR`). Every positional `CoreRM` construction takes the new field.
* **The L code** (`Arena/WhnfDelta.lean`): `lams_upto(k, e)` (`lam_body`'s loop, counting),
  `const_body_at(n, po, pl, value, us, j)` (`const_val_at`'s shape: `lam_body`, then `inst_lp` on
  that body), `head_beta(e)` (`inst_list` from the stack slice, `mk_app_n_from` for the rest),
  `unfold_defn_body(e, n, po, pl, value, us)` (the twin's `unfoldDefinitionAt false`: `app_count_at`,
  `lams_upto`, then either `const_val_at`/`mk_app_n` and `head_beta` at an application value, or
  `const_body_at`/`inst_list` and `mk_app_n_from` up to `min m n`, the twin's `clampTo`).
  `unfold_defn_at` keeps the level check and calls `unfold_defn_body`.
* **`opn`.** Every twin call outside the loops passes `false` (`whnfStep`, `lazyDeltaStep`,
  `deltaIn` without specialised recursors); con-agua runs without the loops (D49), so the L
  functions have no such argument, as `beta_peel` for `betaPeel false`. No deviation row changes.
* **The proofs** (`Arena/WhnfUnfold.lean`, new): `luW_ok`/`callW_lamsUpto`,
  `callW_constBodyAt` (`CoreRM.setCb`, `memoRV_findB`, `cbKey_dk`), `callW_headBeta`,
  `callW_unfoldDefnBody`, `callW_unfoldDefnAt` and `unfoldDefinition_refines'`, now a proof of
  `UnfoldDefOK` (moved to `WhnfDeltaRefine.lean`) over `UnfoldCallees` (`lam_body`,
  `app_count_at`, `InstLPOK`, `InstRangeOK`). The knot takes it as `KnotAllProg.unfold`; the `whnf`
  slot's proofs (`WhnfSlotRefine.lean`) take `UnfoldDefOK` in place of `InstLPOK`. The twin's new
  definitions get `SMono` (`KnotMono1.lean`). `mkAppRange` is `mkAppNFrom` on a prefix
  (`mkAppRange_eq`). The old unfolding's proof went with its code.
* The program: 2187 functions (2180 before: `lams_upto`, `const_body_at`, `head_beta`,
  `unfold_defn_body`, `cb_find`, `cb_put`, `cb_clear`); the closure lists regenerated, and the
  hand-kept call closures (`imFns`, the arm lists, `CrsKeepPB`, `JobsClosed`) take the new names.
  `checker.s` 5 888 866 → 5 906 466 bytes; `pins.bin`, `main.c` and `reasons.h` unchanged.

## 3. Checks

* `scripts/gates.sh` (all 18 steps selected by the manifest change): 18 OK. Failed first: `shake`
  (six imports the moved proof no longer needed, removed). The build includes
  `@con-ron/ConRonBridge` and the axiom guards of the final theorems; no warning.
  `provenance.py check --strict`: 1875 citations, all exact at con-ron c404593b, con-leche 1de69fb3;
  0 markers left (14 inserted, 10 judged unchanged L code: the `false` of `lazyDeltaStep` and
  `whnfStep`, `Caches.empty` through `flush_caches`). `make check` ok.
* `diff-e2e.py --refs` (con-ron c404593b built in `_tmp/ref/con-ron-c404`, con-leche 1de69fb3's
  tests): 884/884 agree (495 accepted, 389 not), REFDIFF 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0,
  kind differs 0. The two new fixtures agree on master's binary too: `proj_pair_fields` is
  accepted, `proj_applied_then_bare` runs into the 10 s limit (the expected 124; about 1.8 GB).
* Census: 1964 proven, 15 not needed, of 1979 targets; 0 sorry; e2e cone 100.0 %.
* Init (con-ron's export, 61 002 declarations; `instructions:u`, `--jobs=1`, one run each, both
  accept): master 1ecf4ce9f 222.001 G, this branch 207.557 G (**−6.51 %**; con-ron measured
  −5.8 % for its port).

## 4. Open points

* Push con-leche 1de69fb3 and con-ron c404593b first, then PLAN.md step 5: `lake env true` in the
  main tree, the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-c404`).
