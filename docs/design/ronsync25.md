# Lane ronsync25: the con-ron sync 12d181e6 → 9cadf631, con-leche's inductive proof tier around `IndSig`

Lane of 2026-12-17 (Opus), con-ron `12d181e6 → 9cadf631` (5 commits: con-ron task #221),
con-leche `e3f386af → 4b413316` (30 commits: con-leche tasks #679, #680). Branch `ronsync25`,
worktree `_tmp/wt/ronsync25`. Neither revision was on GitHub when the lane ran: as in ronsync24,
`bump-con-ron.sh` set the local con-ron path and stopped at `lake update`; the two commits were
fetched from the local checkouts into the worktree's private package clones and `lakefile.toml`
put back to the GitHub URL by hand before `lake update`.

## What changed upstream

con-leche #679 adopted an external PR that rewrote the proof tiers only: the inductive model
around `IndSig`/`Stored`, the recursor in `SetModel/Recursor.lean`, the old install proof deleted
(172 files: `Verify/EnvExt*`, `Verify/Extend/*`, much of `Model/Inductives`, parts of
`Verify/Inductives`, `Semantics/Inductives`, `SetModel`), many lemmas renamed or moved. #680
restored `openPisAtFvars_typeWScoped`. The checker (`Kernel`, `Cached`, `Frontend`, `Driver`,
`Main.lean`) changed in comments only; `pins/` and the test expectations did not change. con-ron
#221 adapts its proofs (`structProjBodies_spec`, deleted upstream, replaced by local lemmas in
`Bridge/Inductives/StructParts.lean`; `GenRec.lean` imports `Verify/Inductives/RecStage`); its
Rust changed in citation comments only.

## What con-agua relied on

Nothing that moved. The report: 1 con-ron theorem changed and 2 new, no definition L cites changed,
0 L items to re-check, 8 citations comment-only (their line ranges unchanged). No module of ours
imports one of the 172 deleted con-leche modules; no file of ours (Lean, scripts, documents) names
one, nor `structProjBodies_spec`; `whnfApp`/`betaPeel` are con-ron checker functions, unchanged.
The build (`ConAgua`, `ConAguaAsm`, `@con-ron/ConRonBridge`) passed on the first try, no error,
no warning. The only edit: `scripts/overview-links-expected.txt` (OVERVIEW cites the `rev` line of
`lakefile.toml`).

## Checks

* `scripts/gates.sh --all` (`CON_RON` the 9cadf631 build in `_tmp/ref/con-ron-9cad`): 17 OK.
  `provenance.py check --strict`: 1854 citations, all exact at con-ron 9cadf631, con-leche
  4b413316. `bump-con-ron.sh --check` ok, `asm_file.py --check` (both parsers agree, `pins.bin`
  up to date), `make check` ok.
* `diff-e2e --refs` (con-leche 4b413316's tests): 847/847 agree (484 accepted, 363 not), REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0. No verdict changes.
* Census: 1734/1750 targets proven (as before), 0 sorry, e2e cone 100.0 %.
* `checker.s` unchanged. Init (con-ron's export, 61 002 declarations; `instructions:u`, one run,
  accept): 220 731 124 957 (ronsync24's branch, the same `checker.s`: 220 731 164 690).

## Open points

* Push con-ron 9cadf631 and con-leche 4b413316, then PLAN.md step 5: `lake env true` in the main
  tree, the shared-cache refresh, and the con-ron build copy to
  `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-9cad`).
