# Lane ronsync15: the con-ron sync a2c19727 → 27711c4d

Lane of 2026-12-08 (Opus), con-ron `a2c19727 → 27711c4d` (78 commits: tasks #205–#208), con-leche
`e9368082 → 0cc8c865` (31 commits: #648–#660). Both were local only (fetched from `~/p/con-ron`,
`~/p/con-leche`), not pushed. Branch `ronsync15`, worktree `_tmp/wt/ronsync15`; no helpers.

## 0. Footprint

`_tmp/bump-27711c4d/report.{txt,md,json}`. con-ron: definitions 40 changed, 17 new; types 4
changed, 1 new; theorems 39 changed, 46 new, 4 removed. con-leche: definitions 39 changed, 48 new;
types 7 changed. L items to re-check: **1** (`prepareMajorL`: `prepareMajor` changed, and its new
callee `prepareMajorProof`); 113 citations moved, 240 comment-only. The 123 declarations of ours
"affected" are textual hits of common names (`Args.closed`, `Part.ofBytes`, `Under`), none a real
use. Changed twin definitions nothing of ours cites: 142 (64 new), all of the `.olean` reader,
the modular driver and the CLI but three (`rulesNeverZero`, `majorIsProof`, `prepareMajor`'s
new arm). `pins/` did not move; 4 files of test expectations moved. Toolchain unchanged
(v4.36.0).

**The bump.** As in ronsync14 (§0 there): the first run failed in `lake update` on the unpushed
con-leche 0cc8c865; `git fetch --refetch ~/p/con-leche 0cc8c865…` into the worktree's private
`.lake/packages/con-leche` (a `tree:0` partial clone), then the bump again (after resetting the
first run's uncommitted `lakefile.toml`, which the bump refuses). Markers after the bump: 2 lines
in 1 file (`Arena/WhnfIota.lean`, `prepareMajorL`). Build after the bump: `KnotMono1` (the twin's
`prepareMajor` reaches `majorIsProof`, whose callees were derived only in `KnotMono2`) and
`WhnfIotaRefine4` (`prepareMajor_nk`).

**The pin.** The bump names a local con-ron path, which the `twin` gate refuses and which must not
land. Nothing is pushed by this lane, so the lakefile and manifest name con-ron by its GitHub URL
at the same revision (27711c4d; con-leche 0cc8c865 through con-ron's manifest), and the private
package checkout's `origin` was set to that URL. **con-ron 27711c4d and con-leche 0cc8c865 must
be pushed** before the main tree's `.lake/packages` can follow (PLAN.md, step 5).

## 1. What con-agua mirrors of the four tasks

con-agua reads the export stream only: no `.olean` mode (D44), no modular modes (D50), and its
CLI is `[--jobs=N] FILE` and `--compare` (`main.c`), not con-ron's option set.

* **#205** (con-leche #649: safe module names, `joinName`): `.olean`/modular paths only. Nothing
  to port.
* **#206** (con-leche #648/#650/#651: the import read's layout, `main_json_model` concludes its
  file, the `.olean` theorems conclude their views): reader and driver theorems of the `.olean`
  path. Nothing to port; our final theorems over the stream are unchanged.
* **#207** (a worker reads its home's files once): modular workers. Nothing to port.
* **#208** (con-leche #652–#660): #652/#653 are con-leche's rules-tier metatheory (nothing
  executed); #654/#655/#659/#660 (`.olean` format 4, v4.37's `ModuleData`, `InductiveVal`'s flags
  by the header's version, `--olean-version`) are the `.olean` reader and its option. con-ron's
  `--olean-version` without `--olean` or `--check-graph` is a usage error; con-agua has neither
  mode, so the option falls under D44 (no row of its own). **#658** (a recursor's major premise
  that is a proof is not head-normalized) changes the kernel: ported (§2).

## 2. con-leche #658 in L

* `rules_never_zero(vis, ro, rc)` (`rulesNeverZero`): the first rule's constructor (`env_find` of
  the rule record's word 0, kind `4`), its `induct` (`CI.ctorInduct`) through `ctor_family`, the
  family's `neverZero` word.
* `major_is_proof(mode, vis, d, ro, rc, m)` (`majorIsProof`): `rules_never_zero`, then
  `not_proof_fast`, `is_proof_fast`, then `is_prop_type` of `infer_io(m)`. con-ron's porting trap
  holds here too: `is_prop_type` infers its argument's type, so it is given the major's type
  and the test is whether the major is a proof.
* `prepare_major_proof(mode, vis, d, rec, isK, ro, rc, t, e, c, us, q)` (`prepareMajorProof`): a
  proof major returns the view `(t, e, c, us, q)` unchanged, any other goes to
  `prepare_major_whnf`. `prepare_major` calls it where it called `prepare_major_whnf` (the
  `Nat.succ x` constructor view and the stuck view), as the twin does.

## 3. Proofs

* **Interfaces.** `IotaProg` has the three lookups; `MajorIsProofOK` (ok half, a field of
  `IotaCallees`, supplied by `KnotAllProg.iotaC`) and `MajorIsProofE` (error half, a field of
  `PmG`, supplied by `KnotAllProg.prepareMajorE`) are stated as `MajorToCtorOK`/`MajorToCtorE`.
* **`Arena/MajorIsProofRef.lean`** (new): `rnzW` (generated model) and `rnz_ok` (the run: memory
  unchanged, `decBool r = rulesNeverZero fe rules`, from `decRules` at the slice), tagged
  `@[refines rulesNeverZero]`; `mipE` (unified model, `is_prop_type` inlined through `iptE`) and
  `mip_ref` (both outcomes; errors the `infer_io` slot's and `is_prop_type`'s);
  `majorIsProof_refines'` (`@[refines majorIsProof]`), `majorIsProofE_of`.
* `ipt_ref'`: `ipt_ref` needed of `StuckCallees` only the store's readback (`CoreDen`) and the
  level cache; stated over those two, so `iotaC` can supply `major_is_proof` without
  `KnotAllProg.stuck` (which is built from `iotaC`). `ipt_ref` is its instance.
* `WhnfIotaRefine4`: `pmpE` (model of `prepare_major_proof`, `pmwE` inlined; the name `ppE` was
  taken), `pmp_ref` (both outcomes), `pmJ2_ref` over it, `pmTailT` through `prepareMajorProof`;
  `prepareMajorProof_found` for `prepareMajor_found`.
* `KnotMono1` derives `numArgs` … `isProofFast`, `isPropType`, `majorIsProof`,
  `prepareMajorProof` before `prepareMajor` (moved from `KnotMono2`).
* `iotaKeptFns` and `coreFns` take `major_is_proof`, `prepare_major_proof` (`rules_never_zero`
  too in `coreFns`).

## 4. Integration

* `checker_prog.py`: 2024 functions (was 2021), 0 stubs; nvFns 1689 (+`rules_never_zero`). A first
  run with `CHECKER_PROG_BUILT_ONLY=1` while `WhnfIotaRefine4` was broken dumped only 1114 modules
  and wrote 1809 functions with 6 stubs: discarded, regenerated once the L modules built.
* The hand-kept closure lists (`imFns`, `kdFns`, `cdFns`, `armPos/Hb/Rc/Ta/Ma/Mc/OwnFns`) take the
  three new functions. Their other callees are in the lists or their leaf lists already (a first
  attempt that also added the `has_loose_bvar`/`hb_*` walks, which the leaves cover, failed the
  write-set checks).
* `checker.s` regenerated; `pins.bin` unchanged.

## 5. Checks (final tree)

* `scripts/gates.sh --all`: 17/17 OK (build 543 s; warnings: 91 changed modules, 0 warnings).
  No `sorry` and no `axiom` in the sync's diff. `provenance.py check --strict`: 1695 citations,
  all exact at con-ron 27711c4d, con-leche 0cc8c865; no marker left (2 after the bump).
  `bump-con-ron.sh --check` OK (§0's pin). `asm_file.py --check`: current (`pins.bin` unchanged);
  `check-asm` OK.
* `diff-e2e --refs` (con-leche 0cc8c865's tests; con-ron 27711c4d built in `_tmp/ref/con-ron-2771`,
  `con-ron-lean-twin`): 830/830 agree (469 accepted, 361 not), REFDIFF 0,
  UNSOUND/INCOMPLETE/CRASH/TIMEOUT 0 (the 7 `nat_size_limit_*` skipped, D49). #658's fixtures:
  `acc_major_reduce`, `proof_major_stuck`, `whnf_core_loop`, `whnf_delta_loop` all reject (exit 1)
  as con-leche expects; master's binary accepts `acc_major_reduce` (exit 0) and runs past 25 s on
  the other three. `tests/corners`: 9 agree, 1 INCOMPLETE (`natval_escaped_digits`, D60, as before).
* Cost (`instructions:u`, `Init` export `init435.ndjson`, `--jobs=1`, one run each, both accept):
  master 3ae9fec67 203 781 076 378, this branch 204 068 917 207 (+0.14 %). con-ron measured
  +0.33 %, con-leche +0.48 % for the same gate.
* Census: 1575/1591 targets proven (was 1572/1588: the three new ones, proven), 0 sorry, e2e cone
  100.0 %; the one `todo` and the 14 bad links are as before.

## 6. Open points

* No new deviation. `--olean-version` has no counterpart (no `.olean` mode, D44).
* `bump-con-ron.sh` still does not fetch an unpushed con-leche into the package checkout
  (ronsync14 §10), and with an unpushed con-ron the lane must re-pin by hand (§0).
