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

PLACEHOLDER

## 3. Checks

PLACEHOLDER

## 4. Open points

PLACEHOLDER
