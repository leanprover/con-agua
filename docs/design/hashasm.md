# Lane `hashasm`: hand-written x86 for the hash on the intern path (measurement lane)

Lane of 2026-11-27, from master `cfdc65f88`. Question: does the hash calculation on the intern
path gain wall time from hand-written x86 (the `FnSimAt` asm escape)? Answer: no, not enough to be
worth a proof; the user decided to stop here (§5). Only this journal landed. The unproved prototypes were on
branch `hashasm-proto` (commits `bd251be22` va/vb, `420e5de08` vc, `1ea5c98f1` vd, `58bfd8b93`
the harness and the raw data, `49b8b7b50` the last journal state); that branch is deleted.

Machine: AMD EPYC 9455 (96 CPUs), shared, load 1–14 during the runs. Fixture `Init` is
`_tmp/fixtures/init/init435.ndjson`.

## 1. Profile

### Where the time goes (Init, one thread, `perf record -e cycles:u`, master)

| function | cycles | instructions (exact, asmprof) | calls | instr/call |
|---|---:|---:|---:|---:|
| `app_find` | 14.8 % | 5.10 % (10.33 G) | 160.2 M | 64.5 |
| `intern_app` (calls `app_find`, `app_push`) | 2.0 % | 4.41 % (8.93 G) | 152.0 M | 58.7 |
| `app_push` (includes the in-place growth) | 1.4 % | 2.82 % | 69.1 M | 82.6 |
| `lam_find` | 1.9 % | 0.56 % | 17.6 M | 64.0 |
| `forall_find` | 1.0 % | 0.20 % | 6.5 M | 63.4 |
| all cons-table finds (ConsLib, 18 tables) | 20.1 % | | | |
| all memo finds (MemoLib: `ilm_find` 4.6 %, `apd_find` 1.7 %, …) | 16.4 % | | | |
| `lit_hash` (already hand asm) | 0.04 % | | | |

ronsync9's 35.6 % for "the `*_find`s" is the cons finds and the memo finds together. The memo
finds are another template (MemoLib); this lane looked at the cons tables, as briefed.

Other fixtures (cycles, one thread):

| fixture | wall | `app_find` | cons finds | memo finds | `*_push`/`*_put` | `intern_*` |
|---|---:|---:|---:|---:|---:|---:|
| Init | 14.8 s | 14.8 % | 20.1 % | 16.4 % | 4.1 % | 2.5 % |
| `arena/good/perf/app-lam` | 8.5 s | 35.9 % | 44.5 % | 12.6 % | 27.5 % | 2.3 % |
| `arena/good/perf/beta-ladder` | 2.0 s | 30.8 % | 44.3 % | 8.6 % | 26.7 % | 2.9 % |
| `e2e/eager_open_nat_control` | 2.2 s | 25.5 % | 30.7 % | 10.9 % | 21.2 % | 2.5 % |
| `arena/good/perf/let-ladder` | 0.8 s | 32.0 % | 36.9 % | 8.7 % | 29.0 % | 4.1 % |

### The hash itself is not the cost: the find is memory-bound

`perf annotate` of `app_find` on Init (cycles; a sample lands on the instruction after the one that
stalls):

* **58.7 %** on the instruction after the slot load `movq (%rax,%r11,8), %r11` (the cache miss
  of the home slot),
* 7.6 % after the record load (the miss on `AREC[v-1]` of a fragment hit),
* 6.5 % after the table header load, 4.2 % on the slot bounds check (waiting for `mulhi`),
* the mix (`imul` golden, `shr`/`xor`, `mulq`) and the fragment: about 2–3 %.

`lam_find` (60 % + 9 %) and the memo finds (`ilm_find` 48 %, `apd_find` 45 % on one compare after
the load) look the same. So at most about a quarter of a find's cycles are instructions that hand
asm can remove; the rest is the latency of one or two misses per lookup, which no instruction
sequence changes.

### Probe counts (a better mix?)

Counted with an instrumented `checker.s` (a counter per call, per loop-head pass and per hit return
of every `*_find`), Init:

| table | calls | probes/call | hit % |
|---|---:|---:|---:|
| `app_find` | 160.2 M | 1.25 | 51.7 |
| `lam_find` | 17.6 M | 1.20 | 55.4 |
| `forall_find` | 6.5 M | 1.27 | 43.8 |
| `const_find` | 3.4 M | 1.29 | 84.1 |
| `proj_find` | 3.7 M | 1.41 | 36.5 |
| `imax_find` | 0.9 M | 2.59 | 14.5 |
| memo finds (`ilm`, `apd`, `crm`, `ilp`, …) | | 1.00–1.18 | |

1.25 probes per find is close to what linear probing gives with a perfect hash at these loads;
the extra probes mostly read the same cache line. Even 1.00 probes would save about 0.25 × 28
instructions per `app_find` call (1.1 G on Init, 0.5 %) and few misses. So a better mix cannot
gain anything measurable, and it would be a twin deviation (the mix is already D36/D43). Also
shortening the mix's dependency chain (three dependent multiplies, FNV ×2 in `intern_app` and the
golden multiply in the find, ~12 cycles before the miss can start) saves at most a few cycles
against a miss of ~100+: below 0.3 %. Not prototyped.

### What the compiler emits for `app_find` (`checker.s`) and what is suboptimal

* a 104-byte frame; `t` and `h` spilled to it at entry and reloaded as memory operands of `imul`;
  `r` (`sa[1] + 2`) and the fragment `q` live in frame slots and are reloaded every probe;
* the slot array's base `96(%r15,%rsi,8)` reloaded every probe, the record array's base twice per
  candidate; the slot bounds check every probe (a memory `cmp`), the record bounds check twice;
* the 48-bit value mask and the 32-bit mask rematerialised with `movabs` in the loop;
* the match loads the record word twice (two half-word compares) where one 64-bit compare with
  `f | a << 32` does (valid when `f`, `a` < 2^32, which the asm checks);
* the advance `j := (j + 1) * u64(j + 1 < n)` as 7 instructions (`lea` ×2, `cmp`, `mov` ×2,
  `cmovb`, `imul`) where `add`/`cmp`/`cmovae` do;
* dead `jmp`s after `jmp`s. No rotate is missed: the mix has no rotate.

Since lane asmesc's pilot (2026-11, 110.9 instructions per call), the leaf back end and the
callee-saved registers brought `app_find` to 64.5 instructions per call. That leaves less to take.

`intern_app` (58.7 instructions per call) is the bigger overhead around the hash: a stack check, a
64-byte frame, the FNV hash through frame slots, the scratch skip, the call with its fuel check and
four result registers stored to the frame, then the tier base added. Its instruction count equals
`app_find`'s.

`app_push`'s cost on the ladders (22 % of app-lam's cycles) is the in-place growth (D38): its
rehash loop reads each live entry's record (62 % of `app_push`'s samples on one load: a miss per
entry, in slot order, i.e. random record order) and recomputes its FNV hash and home. Memory-bound
as well; not in this lane's scope.

## 2. Variants (unproved, measurement only)

Each replaced whole `ca_f_NAME` bodies in the committed `checker.s`, built with `cc -std=gnu23
-O2 -pthread main.c X.s`. Every variant: `scripts/diff-e2e.py --bin`, 766 agree, 0 unsound, 0
incomplete, 0 crash.

* **va**: `app_find` in hand asm, a leaf. Frameless; descriptors loaded once; one prologue check
  that the slots `r ‥ r + n` lie in the array, so no per-probe bounds check; `f`, `a` < 2^32
  checked once and the match as one 64-bit compare; fragment and mask in registers; the advance
  as `add`/`cmp`/`cmovae`; L's per-probe fuel kept. 56.8 instructions per call (compiled: 64.5):
  the prologue's checks eat most of the saving.
* **vb**: va's template for the six packed exact finds (`app lam forall const max imax`, whose
  compiled bodies are identical up to descriptor offsets).
* **vc**: vb plus `intern_app` in hand asm with `app_find` inlined for both tiers (hash, mix,
  fragment, packed key once in registers; the scratch skip; `call ca_f_app_push` on a miss).
  Not a leaf: the asm escape would first need calls from hand-written code (`AsmOk` has no
  hypothesis about callees today). `app_find` + `intern_app`: 123.2 → 76.0 instructions per call.
* **vd**: the leaf-only form of vc: a hand-asm leaf `app_lookup(f, a)` (vc without the push) and
  `intern_app` as the compiler would compile an L body calling it (frame, spills, fuel, stack
  check written in the compiler's style). Needs an L change, no framework change.

### Instructions (`instructions:u`, exact; a secondary measure)

| fixture | master | va | vb | vc | vd |
|---|---:|---:|---:|---:|---:|
| Init | 202.633 G | 201.404 G (−0.61 %) | 201.153 G (−0.73 %) | 194.681 G (−3.92 %) | 198.619 G (−1.98 %) |
| app-lam | 39.267 G | 38.639 G (−1.60 %) | 38.496 G (−1.96 %) | 37.179 G (−5.32 %) | 38.047 G (−3.11 %) |
| beta-ladder | 11.404 G | 11.309 G (−0.84 %) | 11.266 G (−1.21 %) | 10.934 G (−4.12 %) | 11.153 G (−2.20 %) |
| eager_open_nat_control | 15.419 G | 15.105 G (−2.03 %) | 15.073 G (−2.25 %) | 14.594 G (−5.35 %) | 14.896 G (−3.39 %) |

Per call on Init (asmprof): `app_find` 64.5 → 56.8; `app_find` + `intern_app` 123.2 → 76.0 (vc).

## 3. Wall time

Every round runs each (fixture, jobs) cell in random order, and in each cell every binary in
random order; all binaries are copies in one directory, with a control pair (`master_c`, a copy
of `master`). The effect is the **median of the per-round paired differences** (bootstrap 95 %
CI); a single preempted run moves the mean by several percent, so the median and the Wilcoxon
signed-rank test carry the conclusion. `d_z` = mean / sd of the paired differences.

### Summary (run w3; va from run w2, 12 rounds)

| | Init 1 thread | Init 16 threads | app-lam 1 / 16 | beta-ladder 1 / 16 | eager_open 1 / 16 |
|---|---:|---:|---:|---:|---:|
| control (`master_c`) | −0.20 % (p 0.84) | −0.20 % (p 0.41) | −0.02 / +0.17 % | −0.27 / +0.29 % | +0.04 / +0.34 % |
| va (`app_find` leaf) | −0.34 % (p 0.20) | −0.90 % (p 0.23) | −0.08 / +0.12 % | −0.61 / +0.05 % | **−1.21 / −1.81 %** |
| vb (six finds, leaf) | −0.52 % (p 0.29) | **+1.29 %** (p < 0.001) | −0.27 / +0.09 % | −0.81 / −0.03 % | **−1.18** / −0.94 % |
| vc (`intern_app` + find, non-leaf) | **−2.46 %** (p < 10⁻⁵) | **−3.12 %** (p < 0.001) | **−1.65 / −1.10 %** | **−1.96 / −0.70 %** | **−3.61 / −3.40 %** |
| vd (leaf `app_lookup` + L change) | **−1.57 %** (p < 10⁻⁵) | −0.75 % (p 0.08) | −0.72 / −0.66 % | **−1.05** / −0.66 % | **−2.32 / −2.27 %** |

Bold: Wilcoxon p < 0.02. The find leaves alone (va, vb) give at most ~1 % on the small
fixture and nothing resolvable on Init; vb is even 1.3 % slower on Init at 16 threads in both runs
(w2: +1.72 %, w3: +1.29 %), which the instruction counts do not explain (code placement, most
likely: vb moves six functions). The gain is in removing `intern_app`'s call overhead around the
hash (vc), and half of it survives the leaf-only form (vd).

The control pair stays within ±0.3 %. In short: vb about ±1 % (+1.3 % on Init at 16 threads);
vd −0.7 to −2.4 %; vc −2.5 % (one thread) and −3.1 % (16 threads) on Init, −0.7 to −3.6 % on the
others, but vc needs calls from asm.

### Run w3 (20 rounds; master, master_c, vb, vc, vd): all cells

| fixture | jobs | system | median wall s | Δ vs master: median of paired % [bootstrap 95 % CI] | mean of paired % [t 95 % CI] | Wilcoxon p | d_z | n |
|---|---:|---|---:|---:|---:|---:|---:|---:|
| Init | 1 | master_c | 14.814 | **-0.20 %** [-0.89, +0.50] | -1.03 % [-4.26, +2.20] | 0.841 | -0.15 | 20 |
| Init | 1 | vb | 14.801 | **-0.52 %** [-1.10, +0.48] | -1.61 % [-4.54, +1.31] | 0.294 | -0.26 | 20 |
| Init | 1 | vc | 14.427 | **-2.46 %** [-3.61, -2.20] | -5.06 % [-8.53, -1.60] | 1.91e-06 | -0.68 | 20 |
| Init | 1 | vd | 14.603 | **-1.57 %** [-2.12, -1.13] | -2.98 % [-5.48, -0.47] | 1.91e-06 | -0.56 | 20 |
| Init | 16 | master_c | 2.569 | **-0.20 %** [-0.57, +0.35] | +0.08 % [-0.74, +0.91] | 0.409 | +0.05 | 20 |
| Init | 16 | vb | 2.599 | **+1.29 %** [+0.66, +1.84] | +2.50 % [+0.05, +4.94] | 0.000168 | +0.48 | 20 |
| Init | 16 | vc | 2.491 | **-3.12 %** [-3.45, -2.49] | -2.26 % [-3.81, -0.70] | 0.000708 | -0.68 | 20 |
| Init | 16 | vd | 2.549 | **-0.75 %** [-1.19, -0.16] | -0.33 % [-1.22, +0.55] | 0.0759 | -0.18 | 20 |
| app-lam | 1 | master_c | 8.186 | **-0.02 %** [-0.11, +0.08] | +0.07 % [-0.72, +0.87] | 0.869 | +0.04 | 20 |
| app-lam | 1 | vb | 8.171 | **-0.27 %** [-0.39, +0.00] | -0.22 % [-0.85, +0.40] | 0.133 | -0.17 | 20 |
| app-lam | 1 | vc | 8.051 | **-1.65 %** [-1.81, -1.22] | -1.06 % [-2.62, +0.50] | 0.000851 | -0.32 | 20 |
| app-lam | 1 | vd | 8.116 | **-0.72 %** [-0.93, -0.63] | +0.26 % [-1.73, +2.24] | 0.0192 | +0.06 | 20 |
| app-lam | 16 | master_c | 8.233 | **+0.17 %** [-1.14, +0.63] | -0.19 % [-1.06, +0.68] | 0.798 | -0.11 | 19 |
| app-lam | 16 | vb | 8.251 | **+0.09 %** [-1.14, +0.57] | -0.35 % [-1.16, +0.47] | 0.709 | -0.20 | 19 |
| app-lam | 16 | vc | 8.187 | **-1.10 %** [-1.34, -0.36] | -1.00 % [-1.72, -0.29] | 0.00533 | -0.67 | 19 |
| app-lam | 16 | vd | 8.236 | **-0.66 %** [-1.79, +0.43] | -0.74 % [-1.62, +0.14] | 0.123 | -0.40 | 19 |
| beta-ladder | 1 | master_c | 1.781 | **-0.27 %** [-0.46, +0.06] | -0.25 % [-0.77, +0.28] | 0.241 | -0.23 | 19 |
| beta-ladder | 1 | vb | 1.772 | **-0.81 %** [-1.20, -0.15] | -0.66 % [-1.51, +0.20] | 0.0181 | -0.37 | 19 |
| beta-ladder | 1 | vc | 1.753 | **-1.96 %** [-2.31, -1.45] | -1.93 % [-2.87, -0.99] | 0.000965 | -0.99 | 19 |
| beta-ladder | 1 | vd | 1.772 | **-1.05 %** [-1.36, -0.56] | -1.27 % [-1.92, -0.63] | 0.00021 | -0.95 | 19 |
| beta-ladder | 16 | master_c | 1.830 | **+0.29 %** [-0.66, +1.00] | +0.51 % [-0.39, +1.41] | 0.465 | +0.27 | 19 |
| beta-ladder | 16 | vb | 1.807 | **-0.03 %** [-1.86, +0.64] | -0.59 % [-1.44, +0.25] | 0.21 | -0.34 | 19 |
| beta-ladder | 16 | vc | 1.791 | **-0.70 %** [-3.32, -0.18] | -1.56 % [-2.55, -0.57] | 0.00392 | -0.76 | 19 |
| beta-ladder | 16 | vd | 1.798 | **-0.66 %** [-2.05, +0.05] | -1.02 % [-1.84, -0.21] | 0.0289 | -0.60 | 19 |
| eager_open_nat_control | 1 | master_c | 2.131 | **+0.04 %** [-0.11, +0.33] | -0.35 % [-1.25, +0.54] | 0.595 | -0.19 | 19 |
| eager_open_nat_control | 1 | vb | 2.102 | **-1.18 %** [-1.58, -0.80] | -1.86 % [-3.14, -0.57] | 1.91e-05 | -0.70 | 19 |
| eager_open_nat_control | 1 | vc | 2.048 | **-3.61 %** [-3.83, -3.12] | -3.32 % [-4.85, -1.79] | 0.000965 | -1.04 | 19 |
| eager_open_nat_control | 1 | vd | 2.084 | **-2.32 %** [-2.63, -1.64] | -2.10 % [-3.12, -1.08] | 0.00021 | -0.99 | 19 |
| eager_open_nat_control | 16 | master_c | 2.147 | **+0.34 %** [-0.63, +1.05] | +0.71 % [-0.33, +1.75] | 0.374 | +0.33 | 19 |
| eager_open_nat_control | 16 | vb | 2.134 | **-0.94 %** [-1.49, +0.03] | -0.40 % [-1.97, +1.17] | 0.0124 | -0.12 | 19 |
| eager_open_nat_control | 16 | vc | 2.080 | **-3.40 %** [-4.20, -2.20] | -3.24 % [-4.07, -2.40] | 7.63e-06 | -1.86 | 19 |
| eager_open_nat_control | 16 | vd | 2.107 | **-2.27 %** [-2.66, -0.89] | -1.21 % [-2.94, +0.52] | 0.00714 | -0.34 | 19 |

### References (run w4: 3 interleaved rounds, medians)

con-ron: the scripts' default binary (`_tmp/ref/con-ron-integrate/target/release/con-ron`,
refreshed after ronsync9's landing), `--jobs=N FILE`. con-leche: built at `vendor/UPSTREAM`'s
revision `4d3983423b` (lechebench's recipe, v4.36.0, into `_tmp/ref/con-leche-bin/4d398342/`),
`--jobs=N -- FILE`, default verified mode.

| fixture | jobs | master | vc | con-ron | con-leche | peak RSS master / con-ron / con-leche |
|---|---:|---:|---:|---:|---:|---:|
| Init | 1 | 14.75 s | 14.31 s | 14.32 s | 22.07 s | 628 / 392 / 311 MB |
| Init | 16 | 2.58 s | 2.52 s | 2.38 s | 2.20 s | 764 / 672 / 704 MB |
| app-lam | 1 | 8.26 s | 8.02 s | 6.65 s | 2.56 s | 1127 / 1507 / 1253 MB |
| app-lam | 16 | 8.28 s | 8.17 s | 6.67 s | 2.55 s | 1143 / 1648 / 1264 MB |
| beta-ladder | 1 | 1.79 s | 1.77 s | 1.67 s | 0.34 s | 348 / 539 / 212 MB |
| beta-ladder | 16 | 1.81 s | 1.79 s | 1.68 s | 0.34 s | 356 / 548 / 217 MB |
| eager_open_nat_control | 1 | 2.15 s | 2.06 s | 1.93 s | 2.05 s | 517 / 611 / 465 MB |
| eager_open_nat_control | 16 | 2.18 s | 2.08 s | 1.94 s | 2.04 s | 545 / 635 / 468 MB |

L with vc would reach con-ron's Init time at one thread. On `app-lam` and `beta-ladder` both
twins are 3–5× slower than con-leche: an algorithmic gap of the twin, not the hash.

## 4. Proof cost (estimates, had a variant been chosen)

vb ~1 lane-day (one template proof for six finds); vd ~2.5 lane-days (an L change: a lookup
template called by `consInternG`, `consInternG_spec` re-proved, plus the leaf asm proof); vc ~3.5
lane-days (~1.5 for letting asm bodies call compiled functions, ~2 for the body).

## 5. Decision

The user (2026-11-27): "that's not worth it, it just shows that writing L is decent enough. we can
stop here, just record this finding." So there is no hand asm for the cons or memo finds or for
`intern_*`: compiled L is close enough. The finds are memory-bound (the home-slot miss
dominates, the mix is ~2–3 % of `app_find`), the compiled probe loop is tight, the probe counts
are near 1, and a mix change would be a twin deviation for no gain.

Measurement lessons: the same binary run from another directory can differ by up to 3 % wall
(ronsync9), so compare copies in one directory and always include a control pair (a binary
against its own copy); use the median of the paired differences, not the mean, on this shared
machine.
