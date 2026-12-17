# Lane ronsync24: the con-ron sync 91712d9d → 12d181e6, the level normal form as a map

Lane of 2026-12-17 (Opus), con-ron `91712d9d → 12d181e6` (11 commits: con-ron task #220),
con-leche `65745f48 → e3f386af` (10 commits: con-leche task #678). Branch `ronsync24`, worktree
`_tmp/wt/ronsync24`; three helpers (forks, own worktrees and branches `ronsync24-flat`,
`ronsync24-nf`, `ronsync24-go`, one file group each, merged in). Neither revision was on GitHub
when the lane ran: `lakefile.toml` and the manifest name con-ron by its GitHub URL at 12d181e6;
the package clones were fetched from the local checkouts (`bump-con-ron.sh` set a local path,
which was put back to the GitHub URL by hand before `lake update`).

## 0. Footprint

`_tmp/bump-12d181e6/report.{txt,md,json}`: con-leche definitions 4 changed, 38 new, 5 removed
(`Guarded`, `addConst`, `addGuard`, `normAux`, `normWeight`); con-ron's Lean twin unchanged in
what L cites (its `lvlEq?` calls `Level.isEquiv`). L items to re-check: **10**; declarations of ours
affected: 159 (97 theorems) in 72 files, nearly all through the hand-kept function lists.
`pins/` unchanged; test expectations: two new fixtures. Toolchain unchanged (v4.37.0).

## 1. What changed upstream

con-leche #678: `leq l r = l == r || flatLe (flat l) (flat r) || leqNF l r`, `isEquiv l r =
l == r || flat l == flat r || isEquivNF l r`. The cheap stage `flat` reads a level as the maximum
of offset bases (sound, answers only `true`). The normal form is a map from keys (guard, optional
parameter) to the largest offset, built bottom-up by `normGo` (`imax` chains linear), memoised per
`max`/`imax` node with a `max`/`imax` child, minimised and compared as a canonical form
(`norm_eq_iff`); `isAlwaysZero` against `0`, `simpleView` for two simple levels. con-ron #220
ports it with the porting ruling's free choices: an association list of pieces with set-guards,
a `ron::HashMap` memo, and proves each stage against `Level.eval` (`Refine/LevelCmp*.lean`).

## 2. The port

**L code** (all on the level scratch heap, three-word cells):

* `Arena/LevelFlat.lean` (new): the cheap stage as con-leche has it (`fl_ins`, `fl_union`,
  `fl_const`/`fl_above`/`fl_drop`/`fl_prune`, `fl_add1`/`fl_succ`, `add_off`, `fl_to_level`,
  `fl_any_off`, `fl_beq`, `flat`, `fl_any_le`, `fl_le`), and `is_simple`, `sv_base`/`sv_k`
  (`simpleView`), `simple_le`. A flat list is a chain `[base, k, next]`; `fl_ins` orders by the
  base pointer's word (only soundness is read).
* `Arena/LevelNorm.lean` (rewritten): guards as sets (`lg_has`, `lg_sub`, `lg_sub_cons`,
  `lg_add_guard`, `lg_union`, `lg_erase`, `lg_eq`), the normal form as an association list with
  distinct keys (`nf_key_is`, `nf_ins` merge on insert, `nf_union`, `nf_add1`/`nf_succ`,
  `nf_extend`), the conditions (`cd_any_in`, `cd_without`, `cd_add`, `nf_conds`), `nf_imax_go`/
  `nf_imax`, the domination `pc_le`/`pc_any`/`pc_all` (kept).
* `Arena/LevelNormGo.lean` (new): the memo, a persistent binary trie keyed by the level pointer
  (`mm_find`, `mm_put`, branching on `l * golden`, path copying: the heap only grows, so no frame
  reasoning beyond `HeapExt`); `norm_go` arm by arm as `normGo`; the canonical form `nf_keyeq`,
  `nf_undom`, `nf_min` (always a new list, as con-ron), `nf_has`/`nf_all_in` (set equality of
  the minimised lists, con-ron's `nf_canon_eq`).
* `Arena/LevelEquiv.lean`: `leq_nf`, `equiv_nf` (`lv_always_zero` against `0`), `lv_leq_top`,
  `lv_equiv` in con-leche's three stages; `NormProg` now bundles `FlatProg`, `NormGoProg`,
  `NfCanonProg`. `Arena/LevelZero.lean`: `lv_always_zero`'s generated model `azW`.
* Deleted: `lg_add_const`, `lv_norm` (the guarded list of #677).

**Proofs.** The refinement is semantic, as con-ron's: every stage is sound against `Level.eval`,
the normal-form stage complete, and con-leche's `leq_iff`/`isEquiv_iff`/`leqNF_iff` close
`leqTopW_ok`/`equivW_ok` with their statements unchanged (nothing downstream changed).

* `LevelCellRel.lean`: cells, `bindK`/`bindR`/`bindT`, names and offsets (from the old
  `LevelNormRel`).
* `LevelNFSpec.lean`: the abstract side (con-ron's `KeyEq`/`NFOK`; `insA`, `unionA`, `succA`,
  `extendA`, `condsA`, `imaxA`), each exact for `evalList` and `NFOK`-preserving.
* `LevelNormRel.lean`: the decoders `GdR`, `KeyR`, `PcR`, `NfR`, `CdR` and every NF operation as
  its list function.
* `LevelFlatRel.lean`: `FlR`; `flatW_ok` (the flat list is exact), `flLeW_ok`, `flBeqW_ok`
  (sound), `isSimpleW_ok`, `simpleLeW_ok`.
* `LevelNormGoRel.lean`: the memo invariant `MmR` (every node an exact `NFOK` entry; no shape
  invariant: a miss only recomputes), `normGoW_ok` by induction on the fuel, and the canonical
  form (con-ron's abstract `canon_abs` and its lemmas, ported onto `KeyEq`/`NFOK`).
* `LevelEquivRel.lean`: `azW_ok`, `leqNFW_ok`, `equivNFW_ok`, `leqTopW_ok`, `equivW_ok`.

The level files (L code and proofs, 15 files): +4 094 / −564 lines.

**Generated data and lists**: the program (2173 functions, 0 stubs; 2 gone, 44 new), the call
closures, `checker.s`; the hand-kept function lists that name level functions follow the new
closures (`LoopDeclAgree`'s `cvgOwn` chunks: 1, 3, 4, 5); the modules whose closure checks
unfold the level functions `import all` the three new L modules.

Census links: `mm_find`/`mm_put` and their refinements name `normGo` (`Memo` is a type, not a
census target); their citations still name `Memo`.

**Deviations**: D64 rewritten (representation only: association list with set-guards as
con-ron, a pointer-keyed heap trie for the memo, the flat order by pointer word).

## 3. Checks

* `scripts/gates.sh --all` (`CON_RON` the 12d181e6 build in `_tmp/ref/con-ron-12d1`): 17 OK.
  Every one of the 127 Lean files the sync changed was elaborated in this worktree with the shared
  cache kept out (`LAKE_COLD=1`), no warning. `provenance.py check --strict`: 1854 citations, all
  exact at con-ron 12d181e6, con-leche e3f386af; no marker left. `bump-con-ron.sh --check` ok,
  `asm_file.py` both parsers agree (`pins.bin` unchanged), `make check` ok. No `sorry`, no axiom.
* `diff-e2e --refs` (con-leche e3f386af's tests): 847/847 agree (484 accepted, 363 not), REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0. `tests/corners`: 47 agree, 1 INCOMPLETE
  (`natval_escaped_digits`, D60, as before). No verdict changes.
* Census: 1734/1750 targets proven (15 n/a, 1 todo `maxNatSizeDefault` as before), 0 sorry, e2e
  cone 100.0 %.
* The new fixtures `level_dup_chain`, `level_dag_tower` accept.
* Performance (`instructions:u`, one run each, both accept):

  | input | master 442741fd1 | this branch |
  |---|---:|---:|
  | Init (con-ron's export, 61 002 declarations) | 220 771 239 822 | 220 731 164 690 (−0.02 %) |
  | `level_dup_chain` | 222.26 G | 0.261 G |
  | `level_dag_tower` | 3.378 G | 0.622 G |

## 4. Open points

* Push con-ron 12d181e6 and con-leche e3f386af, then PLAN.md step 5 (for this sync and the
  still-pending one of ronsync23): `lake env true` in the main tree, the shared-cache refresh, and
  the con-ron build copy to `_tmp/ref/con-ron-integrate/target/release/con-ron` (from
  `_tmp/ref/con-ron-12d1`).
