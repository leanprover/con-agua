# Lane ronsync11-noterm: the con-ron sync 2181be23 → 54e7e28d

Lane of 2026-11-29 (Opus), con-ron `2181be23 → 54e7e28d` (Task #189, 5 commits, branch
`bump-noterm`, local only), con-leche `ec489447 → d8e621ea` (branch `agent/noterm`, 564
commits, local only). Both revisions were fetched into the reference clones `_tmp/ref/con-ron`
and `_tmp/ref/con-leche` from the local repositories, as in ronsync10; the script needed no
change.

## 0. Footprint

`_tmp/bump-54e7e28d/report.{txt,md,json}`.

**Upstream.** con-leche removed its Term layer: the `Term`/`interp`/`denote` semantics is gone,
replaced by one evaluation `Expr.eval` (`ConLeche/IsModel.lean`) and value-level models
`ConLeche.Model.EnvModel`; `ConLeche/Denotes.lean` (`Model V env`), `Model/Denotes`,
`Model/OfEnvModelM`, `Model/EnvModelM` and `Verify/Denote/*` are deleted, the model-free kit moved
to `Verify/{IndFrame,ConstsBound,TeleOpen,OpenVars,InstallGuards}`, and the capstones state
`IsModel V model C` of the input's constants. con-ron #189 follows (intermediate model statements
`Nonempty (EnvModel V …)`, plus `NodupNames` where `no_constant_of_False` reads by `find?`). The
twin and the Rust changed in comments only: no L item to re-check, 6 comment-only citations;
`checker.s` and `pins.bin` are byte-identical. `pins/` and con-leche's test expectations did not
move. Toolchain: upstream still v4.36.0.

**Patches.** All eight applied unchanged; `--refresh-patches` moved two of them by offsets and
blob ids (`con-leche/0002`, `con-ron/0002`). None was dropped: every target still exists and none
is upstream.

## 1. The port

* Imports: `ConLeche.Verify.Denote.IndFrame` → `ConLeche.Verify.IndFrame` (3 files).
* **Statements (decision D2: delete `Denotes.lean`, restate the Twin over `IsModel`).** Every
  model conclusion `Nonempty (ConLeche.Model V env)` is now con-leche's capstone form
  `∃ model, IsModel V model (· ∈ constantsOf rc.decls.toList)`: the records con-leche's parser
  reads from the input have a model in every set theory.
  - Single file: `twinAccepts_model`, `twinAcceptsPooled_model`, `checkerFile_model_exists`,
    `checkerFile_threads_model`. The pure fold's accept of the prepared stream (`∃ pins preC rc
    env, … checkDeclsPure … = .ok env`) stays in the statement; the model was of `env` (prelude
    and records), it is now of the parsed records (con-leche's `main_json_model`).
  - Compare: `twinComparesAccepts{,Pooled}_model`, `checkerFile_compare_model`,
    `checkerFile_compare_threads_model`. The model was of the side-recorded prepared challenge
    (holes as axioms), it is now of the challenge's records (`isModel_sideRecords`: the same
    models); `preC` left the statement (con-leche's `main_compare_json_model`).
  - Internal: `stagesCPooled_model` concludes `EnvModel`, `NodupNames` and `RecordsStored`.
  The no-`False`, accept, verdict and register theorems are unchanged.
* `Final/TwinStored.lean` restates con-ron's `pureRun_recordsStored`, `mixedRun_facts`,
  `mixedRun_recordsStored` (upstream's proofs): their file, `ConRon/MainTheorem/PureStored.lean`,
  is not a `module`, so no module of ours can import it. If con-ron makes it a module (or moves
  the three lemmas into `Bridge`), this file goes.
* Audit: `checkDeclsPure_sound_of`'s guard → `checkDeclsPure_inv`, `isModel_of_envModelS'`.

No `sorry`, no axiom added, no deviation added or fixed.

## 2. Checks

* `scripts/lake build`: green, zero warnings in ConAgua.
* `gates.sh`: all 16 OK (after the OVERVIEW anchors were repointed and its model sentences
  restated; `overview-links.sh --update`).
* `diff-e2e` against con-leche d8e621ea's expectations: 766/766 agree (447 accepted, 319 not),
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0.
* `provenance.py check --strict`: all exact. `bump-con-ron.sh --check` ok. `asm_file.py --check`:
  up to date. Census (`--no-build`): critical path 100.0 %, 0 sorry sources.
* `e2e.py` against con-ron's binary was not run: the Rust changed in comments only.
