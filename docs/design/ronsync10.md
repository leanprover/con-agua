# Lane ronsync10: the con-ron sync 62cd8aba → 2181be23

Lane of 2026-11-28 (Opus), con-ron `62cd8aba → 2181be23` (Task #188, 12 commits, branch
`bump-ec489447`, local only), con-leche `4d398342 → ec489447` (branch `agent/fuelfree`, 56
commits, local only). Both revisions were fetched into the reference clones `_tmp/ref/con-ron`
and `_tmp/ref/con-leche` from the local repositories; `bump-con-ron.sh` then found them there
(its `fetch origin` is `|| true`), so the script needed no change.

## 0. Footprint

`_tmp/bump-2181be23/report.{txt,md,json}`.

**Upstream.** con-leche's pure tier is fuel-free: the pure knot is a `partial_fixpoint`,
`whnf`/`inferTypeCore`/… take no fuel, `fueledOps F` is `pureOps`, and `FueledM`, `PairM`,
`Verify/Mono`, `Verify/Fueled`, `Verify/BridgeDecl` (the `*_datF` battery) and `Cached.Runs` are
gone. con-ron #188 follows: Theorem 1 (`pooledAccepts_bridge`) and every bridge lemma lose their
`∃ F`. The Arena twin (the code L mirrors) and the Rust changed in comments only (citation
lines), so no L code and no ROM record changed: `checker.s` and `pins.bin` are byte-identical.
`pins/` and con-leche's test expectations did not move. Toolchain: upstream still v4.36.0.

**Patches.** `con-ron/0002` conflicted in `Inductives/SumInstall.lean` only: its three guard
sites (`have z := z'`, the `pure () >>=` of the new `do` elaborator) were re-made over upstream's
fuel-free proof. The rest applied (offsets refreshed).

**Provenance.** 3 citations moved, 15 comment-only, 1 callee marker on `buildIndexL`
(`ConRon.Arena.F` "changed"), a false hit: the name is the test file's `F` in
`Arena/CoreTest.lean`, which `buildIndexGo`'s local `F` matched. Removed.

## 1. The port

Only proofs changed (`ConAgua/**`: 29 files, +74/−83 lines, 6 of them the moved citation lines), all of the same kind: a twin or con-leche fact
that used to come as `∃ F, … (fueledOps .verified F) …` (or as a `_datF` rewrite of a
`FueledM` run) is now the plain fact at `pureOps .verified`.

* Destructurings lose the fuel (`obtain ⟨c1, F₁, hF₁⟩` → `⟨c1, hF₁⟩`, `job_spec`,
  `checkConstantVal_bridge{,_of_fold}`, `checkOpaqueVal_bridge`, `pooled_fold_records`).
* The `obtain ⟨F, h'⟩ := id h; rw [X_datF] at h'` pairs go (`reduceMembers`, `checkBlockInds`,
  `classRecTysOk`, `targetRecPins`, `genRecCheck`, `familyTelescope`).
* `PrefixOK` is a plain equation: `⟨0, fun _ _ => rfl⟩` → `rfl`, `hF F (Nat.le_refl _)` → `hF`.
* `Cached.Runs.reducedFormer_hasFvar henv h hc` → `reducedFormer_hasFvar (whnf_WScoped henv) h hc`
  (con-ron's own replacement); `fueledOpsM` → `pureOps`.
* Imports that came through the deleted modules: `Verify.InstLevels` (`PosFkc`, `PosCrest`),
  `Verify.InferLemmas` (`PosApp`), `Verify.Inductives.NestContInv` (`BlockRM2`).

**Statements.** The end-to-end corollaries lose their fuel existential:
`checkerFile_model_exists`, `checkerFile_threads_model` (`Final/EndToEnd.lean`),
`twinAccepts_pure`/`_model`, `twinAcceptsPooled_pure`/`_model` (`Final/Twin*.lean`) now say
`checkDeclsPure .verified (pureOps .verified) pins … = .ok …` where they said
`∃ … (F : Nat) …, checkDeclsPure .verified (fueledOps .verified F) pins … = .ok …`. Internal:
`pool_walk` (`Arena/PoolJobs.lean`). `checkerFile_accepts`, the verdict and comparison theorems,
and the harness are unchanged. Axiom guards unchanged.

The ladder was not run (a handful of mechanical edits, by hand). No `sorry`, no deviation added
or fixed.

## 2. Checks

* `scripts/lake build`: 5206 jobs, green, zero warnings in ConAgua (`gates.sh` `warnings`).
* `gates.sh`: all 16 OK (after `overview-links.sh --update`: the UPSTREAM revisions and the
  cited statements; the OVERVIEW text did not mention the fuel and stays).
* `diff-e2e` (the `e2e` gate) against con-leche ec489447's expectations: 766/766 agree (447
  accepted, 319 not), kind differs 0, UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0.
* `provenance.py check --strict`: all exact, 0 markers. `bump-con-ron.sh --check` ok.
  `asm_file.py --check`: up to date.
* Census (`--no-build`): critical path 100.0 %, 0 sorry sources.
* `e2e.py --latest '' --no-perf`: 827 fixtures; con-ron, `con-ron-lean-twin` (rebuilt from this
  branch's vendored twin) and L's `check` agree on accept/not on 825 (482 accept), the other 2
  time out in both references; con-ron and the Lean twin disagree on 0. The Rust binary is the
  default `_tmp/ref/con-ron-integrate` build (62cd8aba): 62cd8aba → 2181be23 changes the Rust
  in comments only (`arena/core.rs`, `arena/checker_base.rs`), so it was not rebuilt.
