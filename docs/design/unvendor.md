# Lane unvendor: con-ron and con-leche as Lake dependencies

2026-12-03. Master was on `leanprover/lean4:v4.36.0` (lane tc436), the toolchain of con-ron and
con-leche, and `vendor/` was pristine con-ron `c536af21` / con-leche `f619b393` plus one patch,
`con-leche/0004` (`natBigHash` in Lean, because our `lakefile.toml` compiled no C). con-ron #201
(no legacy Lean options) and #202 (Aeneas by git, `nomeata/aeneas@88a006c6`, `subDir =
"backends/lean"`) made con-ron an ordinary Lake package; con-ron `4c451831` is `c536af21` + #202,
with `proof/ConRon/**` unchanged (`git diff --stat c536af21 4c451831 -- proof/ConRon` is empty), so
every citation, line range and the census stay as they were.

## What changed

* `lakefile.toml`: `[[require]] con-ron`, git, `rev = 4c451831…`, `subDir = "proof"`. con-leche
  comes through con-ron's manifest (no pin of ours; Lake writes it into our `lake-manifest.json`
  as an inherited entry). The libraries `ConLeche`, `ConRonArena`, `ConRonBridge` and the
  exe `con-ron-lean` (no script built it) are gone; con-ron's own is `scripts/lake build
  @con-ron/con-ron-lean`. `defaultTargets` is `ConAgua`, `ConAguaAsm`.
* Theorem 1 stays a gate: `scripts/gates.sh`'s `build` step and CI's build step run `scripts/lake
  build … @con-ron/ConRonBridge` (Lake's syntax for a dependency's target; a `defaultTargets`
  entry cannot name one). con-ron's `ConRonBridge` globs `ConRon.Bridge.*`, so the
  `Bridge.Modular.*` modules we left out before (they needed patches on `nightly-2026-10-20`) are
  built now too; they build on `v4.36.0`.
* `con-leche/0004` is gone: con-leche's lakefile builds `native/nat_hash.c` (`ConLecheNative`,
  `moreLinkObjs`), and every `lean_exe` of ours links it (below).
* `vendor/` is gone. `scripts/twin.py` reads the two revisions from `lake-manifest.json` and
  names Lake's checkouts (`.lake/packages/con-ron/proof`, `.lake/packages/con-leche`); every former
  reader of `vendor/` uses it: `provenance.py` (its fallback tree when `_tmp/ref` lacks the rev),
  `census.py`, `reasons.py`, `buildstats.py`, `stageb/*`, `conleche_tests.py`, `diff-e2e.py`,
  `e2e.py` (the reference key), the `Makefile`'s smoke test (`PRELUDE ?=` con-leche's checkout; CI's
  `checker` job, which has no Lean, passes its sparse con-leche clone's), CI.
* `scripts/bump-con-ron.sh`: `--refresh-patches` is gone with the patches; `--check` (the gate,
  renamed `vendor` → `twin`) checks that `lakefile.toml`'s con-ron rev is the manifest's, that it
  comes from `https://github.com/leanprover/con-ron` (a local path or fork must not land), and that
  the manifest's con-leche is the one con-ron pins. `--report` keeps everything but the patch
  rehearsal. A bump gives its worktree a private `.lake/packages`, sets the rev, runs `lake update`
  with `MATHLIB_NO_CACHE_ON_UPDATE=1`, then provenance `update`, census-rust, build, census as before.
* The ~40 doc comments citing `vendor/con-ron/ConRon/…` cite con-ron's `proof/ConRon/…` (con-leche:
  `ConLeche/…`). OVERVIEW's links into the twin are permalinks at the pinned revisions (the link
  gate checks links into this repository only).
* vendor/README.md: its history (the bumps, the nightly patches) stays in git
  (`git show 30039dec0:vendor/README.md`); nothing of it is still true but the license note,
  which no longer applies (we copy no upstream file).

## Measurements

* Resolution: `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update` into an empty `.lake/packages` (Kraken
  copied in): 39 s. Without the variable Mathlib's `post_update` hook runs `lake exe cache get` and
  unpacks 9116 oleans, 7 GB, that nothing here reads (that run: 51 s). Materialising from the
  committed manifest (`lake env true`, what a fresh clone, CI or the main tree after landing does)
  runs no hook: 44 s.
* `.lake/packages`: 384 MB of checkouts (mathlib 166 MB, con-leche 102 MB, con-ron 76 MB, Kraken
  37 MB, the rest under 40 MB each); 2.1 GB after the build (con-ron's and con-leche's own
  `.lake/build`, restored from the shared cache by hard link). Mathlib, Aeneas, Batteries, … have
  no `.lake`: cloned, never built.
* Build: `scripts/lake build @con-ron/ConRonBridge` 1767 jobs, 2 min 40 s; then `ConAgua
  ConAguaAsm` 4995 jobs, 10 min (LEAN_NUM_THREADS=24; mostly cache restores). Every `lean_exe`
  (`con-ron-lean-twin`, `romgen`, `census`, `e2e-l`, `e2e-diff`, `romtest`, `compopt-asm`, the
  five benches) and con-ron's `con-ron-lean` link: 36 s; each holds con-leche's C
  `lean_nat_big_hash`.
* Checks: `asm_file.py --check` (`checker.s`, `pins.bin` unchanged), `make check`,
  `diff-e2e.py --refs` (786 fixtures agree, REFDIFF 0, con-ron's binary at `4c451831`),
  `provenance.py check` (1663 citations exact), `bump-con-ron.sh --report 365241b8` (the report
  path end to end).

## After landing (main tree)

`lake env true` (clones con-ron, con-leche, Aeneas, Mathlib, … into the shared `.lake/packages`
at the manifest's revisions; no build, no Mathlib hook), then `scripts/lake build
@con-ron/ConRonBridge` once, so that the worktrees, which share that directory through
`scripts/new-worktree.sh`'s symlink, find con-ron's and con-leche's builds there instead of
building them concurrently. A bump lane's worktree gets a private copy (`bump-con-ron.sh` does it).
