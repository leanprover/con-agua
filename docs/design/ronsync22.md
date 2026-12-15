# Lane ronsync22: the con-ron sync ec96f761 → f902c776, toolchain v4.36.0 → v4.37.0

Lane of 2026-12-15 (Opus), con-ron `ec96f761 → f902c776` (9 commits: con-ron task #218),
con-leche `442df7ed → 0516f9bb` (4 commits: con-leche task #675), Lean `v4.36.0 → v4.37.0`.
Branch `ronsync22`, worktree `_tmp/wt/ronsync22`; three short-lived helpers (forks, same worktree,
disjoint files, `lake env lean` only). Neither revision, nor the Aeneas fork's `76ec5642`, was on
GitHub when the lane ran.

## 0. Footprint

* `_tmp/bump-f902c776/report.*`: con-ron definitions 1 changed (`P00`, the prelude text), theorems
  9 changed; con-leche definitions 4 changed, 2 new (`Expr.withExcl`, `Expr.decEqB`), 6 removed
  (`Kernel/Exclusive.lean`, `Kernel/MixHash.lean`, `natBigHash`, `natHashWordBound`). **L items to
  re-check: 0**; provenance `update`: 1 citation moved (`Level.beq`), 138 comment-only, no marker.
* The toolchain and the twin moved in one lane (the twin at f902c776 needs v4.37.0, the old twin
  does not build on it), as in lane tc436.
* Kraken stays at `ba128349`: the eight modules we import build on v4.37.0 (deprecation warnings
  only, in Kraken).
* `pins/` moved only by the prelude file's name (`leanprover-lean4-v4.37.0.prelude.ndjson`, body
  identical but the meta line, which names the toolchain): `checker.s` changes in the ROM's prelude
  bytes (22 words), `pins.bin` does not. Makefile and CI name the new prelude file.

**The bump.** A private `.lake/packages` (the main tree's, without con-ron's and con-leche's
builds), the three unpushed revisions fetched into it from the local checkouts (`con-ron` from
`~/p/con-ron`, `con-leche` from `~/p/con-leche`, `aeneas` from con-leche's `_tmp/bump437/aeneas`),
then `scripts/bump-con-ron.sh f902c776…` (lake update resolved them locally). The lakefile and the
manifest name con-ron by its GitHub URL at f902c776 (con-leche 0516f9bb through con-ron's
manifest, Aeneas `76ec5642`, Mathlib `v4.37.0`); `--check` ok. **con-ron f902c776, con-leche
0516f9bb and nomeata/aeneas 76ec5642 must be pushed** before the main tree's `.lake/packages` can
follow (PLAN.md, step 5).

## 1. What changed upstream

Nothing executed (con-ron's record "For con-agua"): the hash combinator and the literal hash are
Init's now with the same values, the exclusivity read is the stdlib's `withIsExclusive`. No L code
cites any of the changed or removed con-leche declarations (L has its own hashes, proved against
con-ron's arena), so no L code changed and no citation is stale.

## 2. The toolchain's fallout

No statement changed; 58 files of `ConAgua/` (proofs, plus the state reads below), about 220
lines each way.

* **Equation lemmas keep a body's `let` as a `have`**, and `vcgen` turns it into a local definition
  (`m : Mem := s.mem`) that `grind`, `omega` and the proofs' `simp` sets do not see through. The
  loads of the semantics (`ld8`, `ld64`, `ld32`, `ld8x8`, `scan8`'s arm of `step`) and the arena's
  `tld`/`tcntM` read the state by a bind (`let s ← get`) instead of `let m := (← get).mem`: the same
  functions, now in the shape v4.36.0's equation lemmas presented. `IdTable.ld32_dn` restates its
  right side the same way. The `dsimp only`s that zeta-reduced those lets became idle and went
  (`DefAssignSim`, `Agree`, `GKeep`).
* **`wp` of an `Except`** no longer reduces by `rfl`: `M.of_run`, `M.triple_of_run`, the error
  variants in `ErrSpec`, `AM.of_triple` (`InstLPRef`), `cq_of_run` rewrite with
  `Std.WP.Except.wp_apply_eq` and `Lean.Order.pushExcept_{ok,error}` (con-ron's `AM.of_run`).
* **`vcgen` simplifies** (new `simp` option, on by default): it substitutes the precondition
  `s = s₀` itself (the five `all_goals subst s` workarounds went), splits a callee's conjunctive
  post (the `obtain` of `seed_reread`'s post in the three thread proofs went), closes trivial VCs
  (VC numbers shift), introduces hypotheses in program order, and evaluates ground terms in
  hypotheses (`(72 : Word).toNat` → `72`, `CI.cv + CV.name` → `1`). Positional `case vcN x y`
  and `rename_i` lists were remapped (by matching each old hypothesis to the new one of the most
  similar type: `_tmp/ronsync22/bin/remap.py`); where a proof matched hypotheses against the
  goal's unevaluated constants, `vcgen -simp` with a comment (`NatSizedRef` ×2, `IndexLoops` ×2,
  `SeedReread`), or a literal-index variant of the read lemma (`CmpSeqBank.cq_getElem_rdW_lit`,
  `cq_getElem_rdW0` in `CmpSeqCheck`). Program binders named `v`, `s` now shadow a theorem's own
  (`Fields.readNat_spec`: `‹¬_ + 18 < e›`).
* **`vc_subst` is still needed** (without it, 25 errors in `ConsLibSpecGrow` alone): its header now
  says so; recheck at the next toolchain move.
* **`grind (splits := n)` is ignored** (deprecated for `branches`): all 91 arguments dropped, with
  their two comments, as con-ron did. Where a `first` relied on a bounded `grind` failing fast
  before a specific alternative (`NatShr.shrCore_spec`), the specific alternatives go first.
* `List.utf8Encode`: `EscLink` uses `List.utf8Encode_eq_toByteArray`. Smaller: idle `simp`s get
  `-failIfUnchanged` (`ConsLibSpec`, `IndexLoops`), unused simp arguments dropped (linter),
  `WhnfIotaRefine2` tolerates a goal `simp_all` already split.
* **Shake**: v4.37.0's `lake shake` proposes three imports the build needs
  (`JustifySideRefSide`, `GKeep`, `InlineCorrect`): allowlisted with that reason.
* **Scripts**: `e2e.py`'s con-ron pin writer runs `lake lean`, not `lake env lean`: the pins'
  literal hash is con-leche's `natHash`, whose code is only in the precompiled `ConLecheNative`
  library (con-leche #675), which `lake lean` loads.
* `checker.s`: the ROM's prelude bytes (the meta line names v4.37.0 and its githash), 22 words;
  `pins.bin` unchanged. OVERVIEW names v4.37.0; link expectations updated.

## 3. Checks (final tree)

* `scripts/gates.sh --all` (`CON_RON` the f902c776 build in `_tmp/ref/con-ron-f902`): 17 OK.
  `provenance.py check --strict`: 1819 citations, all exact at con-ron f902c776, con-leche
  0516f9bb; no marker. `asm_file.py --check` ok (both parsers agree, 273 599 directives).
* `scripts/lake build ConAgua ConAguaAsm @con-ron/ConRonBridge`: green, no warning, no `sorry`, the
  axiom guards unchanged; every `lean_exe` and `@con-ron/con-ron-lean` link; `make check` ok.
* `diff-e2e --refs` (con-leche 0516f9bb's tests): 843/843 agree (477 accepted, 366 not), REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0. `tests/corners`: 47 agree, 1 INCOMPLETE
  (`natval_escaped_digits`, D60, as before).
* Census: 1707/1723 targets proven (1 todo, 15 n/a; master 1710/1726), 0 sorry, e2e cone 100.0 %.
* `Init` fixture `init435.ndjson` (`--jobs=1`, `instructions:u`, one run each, both accept): master
  203 165 597 671, this branch 203 165 569 809 (−0.00001 %).

## 4. Open points

* Push con-ron f902c776, con-leche 0516f9bb and nomeata/aeneas 76ec5642 (branch `con-ron`), then
  PLAN.md step 5: `lake env true` in the main tree, the shared-cache refresh, and the con-ron build
  copy to `_tmp/ref/con-ron-integrate/target/release/con-ron` (from `_tmp/ref/con-ron-f902`).
* `vc_subst`: recheck at the next toolchain move.
