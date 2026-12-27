# con-agua: a Lean checker in x64 with an end-to-end proof

## Goal and proof chain

```
machine code (x64)     ⊑  L (deep syntax)            verified compiler, proved once, against Kraken's x64 semantics
L                      ⊑  con-ron's arena model      per function: data refinement, by vcgen + grind
con-ron arena model    ⊑  con-leche's pure checker   con-ron's Theorem 1 (exists)
pure checker accepts   ⇒  consistency                con-leche (exists)
```
Plus an input statement: "the byte buffer holds this stream", connected to con-leche's frontend proofs.

`OVERVIEW.md` describes the result (L, the verified compiler, the final theorem, the trusted base);
`docs/ROADMAP.md` lists parked work and the known capacity limits. Two rules from the start still hold:
**resource exhaustion never reads as accept**, and **no per-function separation logic** (the one memory
fact is that the regions are disjoint and in bounds, proved once in the compiler).

## Proof-style lessons (from con-leche task #356; see con-leche CLAUDE.md "The cached simulation proofs")
- Triples are `Std.WP` (`⦃P⦄ x ⦃Q; E⦄`), not `Std.Do`. `vcgen` reads only `Std.WP`; outside con-leche it needs
  `set_option experimental.vcgen true`.
- Proofs take the form `sym only [<own grind attr>, …] => vcgen [f, callee specs and IHs as terms] <;> finish`,
  one per arm or induction case. Where that short form works, a custom tactic adds little; where proofs are
  long and manual, a well-designed custom tactic is welcome (not a blunt `repeat try …` of every step). Declare the attribute with `register_grind_attr`; in a
  `module` file this needs `public meta import Lean.Meta.Tactic.Grind.Attr`.
- Facts are equations about NAMED functions. Postconditions contain no `∃`, no disjunction and no `fun`. The pure
  side's nested `match` must not reach grind: give one guarded equation per reachable arm. Name the blocks between
  arms, name every `fun`, and name every mode gate.
- Loop IHs and memo bodies go in as named predicates, not as `∀`-triples in the context.
- State callee-spec posts over the program's own arguments. Leave out the initial-state hypothesis. Pin implicits.
- Pass a recursive function to `vcgen` as `f.eq_def`. Keep the case splits that make IHs apply. Prove recursive
  triples by `induction`, not by recursive pattern matching.
- A raised `finish (gen := N)` sets depth, not search; comment it. Failing runs cost far more than passing ones.
- Concrete checks by `decide +kernel` never compare `String`s in bulk: each comparison unfolds to UTF-8
  byte lists, and `List.Nodup`'s instance is slow even on `Nat`s. Program well-formedness goes through
  `Prog.wf_of_wfFast (by decide +kernel)` (names as `Nat` codes in a search tree; DESIGN.md, "Slow
  declarations").
- Every variable of a `grind_pattern` is bound by a term specific to the goal. A multi-pattern with a
  generic piece (`pv P o l`, `R * S`) instantiates once per matching term and splits on each instance's
  hypotheses (600 instances, 52 s in `natShr_spec`); state the lemma in the shape of the callee's post.
- Do not `simp` the condition of a `dite` whose branches hold proofs that use the hypothesis (a
  `Char`'s validity, a `Fin` bound): the casts it leaves cost the kernel seconds. Step through it with
  `dite_eq_left`/`dite_eq_right` and an `iff` for the condition.
- **No `sym only […] => vcgen … <;> finish` on a function with many paths** (an `if t == k { … }`
  dispatch, a run of loads and calls). After `sym` every goal keeps the locals as `setLoc`/`setLocs`
  chains and `finish` crawls through them; the cost grows with each arm (DeclCanonExpr: 1 s for the
  first arm, 58 s for the last, 442 s in all). Use a plain `vcgen [exec, step, …, callee specs]`, then
  `all_goals (try simp only [St.setLoc_loc, St.setLoc_mem, St.setLocs_nil, St.setLocs_cons,
  List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil, Locals.init_nil,
  Locals.init_cons_zero, Locals.init_cons_succ, Cmp.eval, BinOp.eval, Nat.reduceEqDiff, reduceIte,
  beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at *)`, then `all_goals grind [lang_grind,
  arena_grind, …, model defs]` (26 s). Often faster still, and without
  `grind`: `vcgen [exec, step, L.evalE_spec, evalC, evalArgs, setLoc, setLocs, …]` (loads come out
  as `rd64`, with no bound proofs inside terms) and `all_goals simp_all [LocEq, Expr.pval, L.Arena.rd64_rdWC,
  BinOp.eval, Cmp.eval, St.setLoc*, Locals.init_cons_*, Sig.retVal, Sig.retOr, model def, its
  `*_some` continuation lemmas]` (RecGenSpec16 241 s -> 11 s, IndInstallSpec28 209 s -> 6 s).
  Before writing a spec of an L function, grep for an existing one (ProjFnShapeRef re-proved
  IndRealIpf's, 290 s). A lookup `bigProg.lookup "f" = …` by `rfl` compares `String`s with every
  name before it, in the elaborator and the kernel: use positions (`chk_lk`/`prog_bundle`,
  `LoopProgTac.lean`; `front_agree`, `FrontProgAgree.lean`).
- A long `&&`/`||` chain in an `if` costs `vcgen` one path per exit, and consecutive chains multiply.
  Pass `L.evalC_spec`/`L.evalE_spec` (`L/PureEval.lean`) instead of `evalC`/`evalE`, then
  `simp only [Cond.pval, Expr.pval, …] at *` before `grind`.
- **A `grind` that takes minutes on one arithmetic goal (a loop step's digit equation, the value a
  Nat op returns) is not short of lemmas.** It is lost in its own search: the generic multi-patterns
  (`pv_succ`, `pv_set_succ`, `wt_succ`, `wt_add`) instantiate on every pair of terms, and the
  model-based theory combination splits on every pair of `UInt64` terms in a context full of
  abort conditions. Write a lemma in the goal's own shape (same `set64`/load terms, the
  invariant's equation as a hypothesis) whose variables all occur in its conclusion, prove it
  once with explicit rewrites and a `grind` over generalized atoms (seconds), and use it as
  `all_goals first | (with_reducible apply L <;> grind) | grind …` (`with_reducible`: a failed
  `apply` on another goal must not unfold `vpool`, an `Array.ofFn` of size `2^41`; never pick
  hypotheses out by `assumption` with metavariables for the same reason). NatShl 760 s -> 120 s
  (`shl_step_goal`, `shl_result_goal`), NatMul's column step 145 s -> 4 s (`mul_step_goal`).
  Also: destructure an invariant's dead disjunct before `grind` (`PoolOK`'s `ptop0` case split
  every goal of every Nat op: 2x), and after the tiered pool, loops with tier-decoded loads need
  the plain `vcgen` recipe above, not `sym … => finish` (NatDiv's passes 338 s -> 40 s).
- Known vcgen gaps: no `eq_def` fallback; `ite` equations are ignored; an over-applied `ite` doesn't split; specs
  aren't found through projections; precondition-only arguments stay metavariables; pattern lambdas from another
  module don't match; equation generation fails for structural recursion that matches under a bind. Kraken's
  `Program.wp` is new. Record each gap you find as a minimal standalone reproducer in `docs/gaps/` (plain Lean,
  with an expected/observed header).

## Progress census
- **Links.** Tag L code and proofs with the twin function they stand for (`import ConAgua.Census.Attr`; names
  fully qualified, e.g. `ConRon.Arena.bvarBoundMemo`, `ConLeche.Frontend.skipWs`):
  `@[l_impl T]` on the L `FunDecl`; `@[refines T]` on the theorem that proves the L code refines the whole of
  `T` (if the proof is a chain, L ⊑ model and model = `T`, tag every link); `@[refines_part T "label"]` when it
  covers only part of `T` (one arm, the validity half of a scanner, or L code that aborts on cases the twin
  handles, such as `frontRun` on declaration lines). Use `@[refines]` only when the L code aborts nowhere the
  twin does not throw (capacities and the L fuel aside). Arms that together make up a dispatcher are listed in
  `COMPLETE_BY_PARTS` in `scripts/census.py`. Tag in the same commit that lands the code.
- **Census.** `scripts/census.py` builds what it needs (`--no-build` to skip) and prints, per roadmap phase,
  how many targets are proven / proven with `sorry` / have L code / have nothing, by count and weighted by
  Lean and Rust lines (~70 s). `--list [REGEX]` lists targets with their status and links. The exe runs under a memory guard
  on anonymous memory (killed above 6 GB of heap; it peaks at about 0.4 GB of heap, about 6 GB resident with the
  mapped oleans, which grows with the project: page cache, not heap; `docs/design/toolfix.md`). Targets: the
  `ConRon`/`ConLeche` definitions `ConAgua.Final.TwinAccepts` reaches (no instances, auxiliaries, types,
  predicates, ROM data). Proven means every `@[refines T]` theorem uses only `propext`, `Classical.choice`,
  `Quot.sound`; a target reached only through proven targets counts as proven (only sorry-free ones
  cover: a refinement proved modulo `sorry` counts as `sorry` itself and covers none of its callees).
  The `sorry` columns (and `sorry`/`lean_sorry` in the CSV) count every target depending on `sorryAx`;
  of these, **proven locally** (`local`, CSV `local`/`lean_local`, appended at the end of the row) are those
  whose own proof term (and generated `proof_N`/`match_N`/`eq_N` auxiliaries) has no `sorryAx`: it comes
  only through other constants. The report lists the nearest such constants ("sorry sources", by number
  of targets blocked) as a work queue. Locally proven targets still cover none of their callees.
- **Not needed (`n/a`).** A target the L checker deliberately never implements (a deliberate deviation, error
  text, an unused mode, a pure-proof helper) is listed with its reason and deviation id in
  `docs/not-needed.md`, a reviewed table `census.py` reads; it fails if a listed target does not exist or has
  an L function or refinement of its own. n/a targets have their own column and are left out of the
  denominator of every share (proven / locally / L written), so 100% is reachable. Strict: a target that
  is merely covered once its callers are proven stays `todo` and shows in the informational "pending"
  column. CSV: new columns `na, lean_na, rust_na, pending, lean_pending` at the end; `lean_all` stays the
  total, the shares use `lean_all - lean_na` (older rows have no n/a). Add a row to
  `docs/not-needed.md` in the commit that makes the decision; when L later gets code for it, delete the row.
- **Who runs it.** Anyone may run `scripts/census.py` to check the numbers; it is not run routinely any more
  (the end-to-end theorem is sorry-free). `--write` puts its report under `_tmp/census/`.

## Build statistics (file size, elaboration time)
- `scripts/buildstats.py` measures lines per `.lean` file under `ConAgua/`, elaboration seconds per module, and
  every elaboration step above 1 s (Lean profiler, with `file:line`), in its own worktree
  `_tmp/wt/buildstats-run` built without the shared Lake cache, on 16 cores, killed above 20 GB (PSS).
  Default is incremental (only modules changed since the last run are re-measured); `--full` re-measures
  everything (~20 CPU-minutes); `--lines-only` needs no build; `--write` regenerates `_tmp/buildstats/buildstats.md`
  and appends to `_tmp/buildstats/buildstats.csv` (measurements live in `_tmp/buildstats/buildstats.json`). Thresholds are
  constants at the top of the script.
- **Who runs it.** Only the coordinator, a few times a day in the background, on master. Files on the
  watch list (over 1500 lines or 60 s) get split by a lane; a split keeps statements and names stable.
  Declarations on it (a step over 20 s) are investigated by a separate lane off the critical path.
  **No lane adds time gates to merging**; this report is advisory.

## Bumping the twin (con-ron, and the con-leche it pins)
- **State.** con-ron's Lean package (its `proof/` directory) is a Lake dependency: `lakefile.toml`'s
  `[[require]] con-ron` pins it by `rev`, from GitHub; con-leche comes through con-ron's own
  manifest, at the revision con-ron pins (no pin of ours). `lake-manifest.json` records both
  (`scripts/twin.py rev con-ron|con-leche`); Lake checks them out under `.lake/packages/` with
  Aeneas, Mathlib and the rest of con-ron's dependencies, which are cloned but never built (nothing
  of ours imports them). We build con-ron's `ConRonBridge` (Theorem 1, the twin's bridge to
  con-leche: the `build` gate) and what our modules import. We do not change the twin: a fix it
  needs is made upstream, then bumped to. The gate `twin` (`scripts/bump-con-ron.sh --check`)
  checks that the lakefile, the manifest and con-ron's own con-leche pin agree, and that con-ron
  comes from GitHub, not a local path.
- **Citations** (DESIGN.md, "Provenance: citations instead of fingerprints"). Every L `FunDecl` carries
  a line in its declaration block naming the twin code it stands for, at the upstream revision in
  `lake-manifest.json`: `/-- con-ron: ConRon/Arena/Core.lean:3682-3688 ConRon.Arena.flushCaches -/` (path
  relative to con-ron's `proof/`, the block's line range, the qualified name; `con-leche:
  ConLeche/...` for code ported from con-leche; several lines for an L function that merges several
  twin functions; `con-ron: none — <reason>` for L plumbing with no twin). New code: write
  `@[l_impl T]`, run `scripts/provenance.py annotate` (inserts the citation of `T`), or `locate T`
  for the line. `scripts/provenance.py check` (a second, no build) must pass before landing.
  Refinement theorems carry `@[refines T]`/`@[refines_part T "…"]`: the report and the
  staleness ledger use them to find the proofs of a changed twin function.
- **The protocol** (adapted from con-ron's own con-leche sync, its DESIGN.md §7 "Bumping
  con-leche" and `scripts/bump-con-leche.sh`). One lane owns a bump; it runs in its own worktree
  on its own branch, after the lanes that touch the same L code have landed.
  1. **Report first, change nothing**: `scripts/bump-con-ron.sh --report <rev>` (e.g.
     `origin/master`; fetches the reference clones as needed; ~20 s, no build; a con-ron or
     con-leche commit not yet on GitHub is fetched from the local checkout beside this one,
     `$CON_RON_LOCAL`/`$CON_LECHE_LOCAL`, with an UNPUSHED warning: push it before landing). It writes
     `_tmp/bump-<short>/report.{txt,md,json}`: commit counts; **upstream's own task headings**
     between the two revisions (con-leche's `## TASK #N`, con-ron's `### Task #N`; read those
     sections before anything else: they say whether a change touches the executed checker,
     which L must mirror, or only upstream's proofs and tooling); the toolchain; the diffstat
     of the twin's Lean files; whether con-leche's `pins/` (so `pins.bin` and the ROM's pin
     records) and its test expectations moved; and `scripts/provenance.py report <rev>`: every twin
     declaration that changed, is new or is removed (by qualified name, comment-only changes
     excluded), the L items whose citation hits it (directly, or through a changed uncited
     helper one call below a cited declaration), their `@[refines]` theorems, the declarations
     of ours that mention the twin declaration or the L item (textually), the changed types and
     who mentions them, and the changed twin definitions nothing of ours cites or reaches (new
     code to port, or removed code a proof still names). `--diffs` (on by default here) appends
     the diffs of the changed cited code and types. Report the summary to the coordinator
     before touching L.
  2. **The bump**: `scripts/bump-con-ron.sh <rev>` (it writes the report of step 1 again first)
     gives the worktree a private `.lake/packages` (the shared one stays at master's manifest for
     the other worktrees), sets the rev in `lakefile.toml`, runs `lake update` (with
     `MATHLIB_NO_CACHE_ON_UPDATE=1`: Mathlib's hook would unpack 7 GB of oleans we never use),
     checks that con-leche is at con-ron's pin, regenerates `scripts/census-rust.tsv`, runs
     `scripts/provenance.py update --old <old rev>` (relocates moved citations, inserts a `--
     con-ron: CHANGED since …` marker under every citation whose twin code, or a helper right
     below it, changed; a citation is relocated by exact qualified name, never onto a parent
     declaration it did not sit on), builds, runs the census, and lists the changed upstream
     files. Commit the result as one commit (`lakefile.toml`, `lake-manifest.json`, the markers).
     A con-ron commit not yet on GitHub is taken from the local checkout (`$CON_RON_LOCAL`, by
     default `../con-ron`); the pins name GitHub all the same, so push con-leche and con-ron
     before con-agua.
     Judge and delete the markers of functions that need no change BEFORE the build: a marker or a
     comment edited afterwards rebuilds every module above it (ronsync30 built twice this way).
  3. **Reconcile, function by function**, in the order that keeps the tree buildable: a
     twin that does not build on our toolchain is fixed upstream first (then bump to the fix),
     then the L code (data layout and ROM records first when a twin type
     changed, then the functions), then the proofs, in the stages a–d below. Delete each marker when its item
     matches the new twin and its proofs are back; `provenance.py check` lists the markers left
     and the stale `@[refines]` theorems (the staleness ledger). Mirror a redesign exactly: if
     the twin removed a mechanism (a snapshot, a fallback), L removes it too, and the
     deviations it caused move to `## Fixed`. A changed twin definition nothing cites (the
     report's last list) is ported or recorded in `docs/not-needed.md`/`docs/deviations.md`.
     a. **Interface first, one owner** (the lead, before any fan-out): every invariant,
        encoding and reader/writer API the change touches (an `IWOK`, a record pool's reader),
        with its frame lemmas and its `grind` attributes, in one file per invariant or
        encoding. One name per fact: a helper that needs a new shared lemma asks the owner,
        who adds it there. Outside its own file an invariant is never built or destructured
        positionally: use field names, an `of_frame` lemma with defaulted side conditions, or
        `grind`.
     b. **Statements first**: restate every theorem the change touches (`@[refines]` theorems,
        then the relations that mention a changed type, then the end-to-end chain) before
        re-proving any; delete the theorems about removed functions. Never comment a
        declaration out, and no "comment out, then restore" rounds: a proof that breaks stays
        as it is for the ladder, which turns it into `sorry` with a ticket.
     c. **The re-proof ladder**, before any helper starts: `scripts/reproof-ladder.py --rules
        scripts/sync-rules/<sync>.txt --write` (the base's proof, then the sync's codemod rules,
        then its vocabulary; it writes only text that elaborates, leaves the rest at `sorry` and
        lists it in `_tmp/ladder/<worktree>/tickets.tsv`). Write the rules file as you
        restate: every mechanical rename or argument change of the sync is one regex rule, and
        rerun the ladder after each build round of a partial tree (it only looks at what fails).
        Its vocabulary rung is the attribute sets, not pasted lemma names: the rules file says
        `vocab_hook vocab_attr.py` (`scripts/sync-rules/vocab_attr.py`: the encodings' grind sets
        added to `grind`/`sym`/`finish` lists, the scoped spec sets opened before `vcgen`, a
        positional `IWOK` destructuring replaced by `grind`); a new encoding's set goes there and
        into its vocabulary file (`Arena/ErecVocab.lean`, `Arena/IWFrame.lean`).
        Estimate the ladder's yield by the kind of sync: it pays when a sync changes statements
        (renames, argument changes); when a sync changes L code (ported or rewritten functions),
        the old proofs mostly still build after the bump and the work is the ported functions'
        re-proofs, which the ladder cannot do (lane ronsync3: 0 of 54 failing theorems closed).
     d. **Fan out the tickets** by file (at most ~3 helpers). The brief names the files each
        helper owns, the shared rules, and the reply address: the lead's agent id. Helpers
        message only the lead, never the coordinator. A rename of a shared name is the
        owner's, done once with a rule in the sync's rules file, not in merge fix-ups.
  4. **Gates before landing** (besides `scripts/gates.sh`, which runs everything for a bump): `scripts/provenance.py check --strict`
     (no marker left, every citation exact), `scripts/bump-con-ron.sh --check`, zero `sorry` in
     what the sync touched and the axiom guards (`#guard_msgs in #print axioms`) unchanged,
     `python3 scripts/asm_file.py` then `--check` (`checker.s` and `pins.bin`: a twin bump that
     moves `pins/` changes `pins.bin`), `scripts/e2e.py --latest ''` (verdicts on every
     fixture, with con-ron's binary rebuilt at the new revision: `CON_RON`),
     `scripts/diff-e2e.py --tests DIR` against con-leche's expectations at the new revision
     (`DIR`: `git -C _tmp/ref/con-leche archive <rev> tests | tar -x -C _tmp/<lane>/`; the
     reference clone's checkout stays where it is), and the census. Announce it in the lane's journal: what changed upstream,
     the report's numbers, markers before and after.
  5. **After landing** (the coordinator, once the sync is on master): `lake env true` in the main
     tree (checks the new revisions out in the shared `.lake/packages`, no build), refresh the shared Lake
     cache with `scripts/cache-reset.sh` (builds master, keeps only master's
     entries; a sync obsoletes most of the old ones), and copy the sync's con-ron build to the
     scripts' default `_tmp/ref/con-ron-integrate/target/release/con-ron`.
  Never bump the toolchain and the twin in the same step.
- **A sync without code changes** (upstream changed documents, tests, proofs, or code L does not have).
  If the report of step 1 names no function to port, run, in a fresh worktree, only
  `scripts/bump-con-ron.sh --no-code <rev>` (about 7 minutes, 6 of them the build; the sync to con-ron 7570e7d7 replayed, 2026-12-27), in place of steps 2 to 4. It moves the
  pins and citations, prints which cited twin code changed, inserts no markers, and runs
  `scripts/gates.sh --no-code`. That mode refuses unless nothing changed but the two revisions, comments and
  documents (the test and the reason for every skipped gate: `scripts/gate_select.py`), so `checker.s`,
  `pins.bin`, `main.c` and `reasons.h` are master's. Read the changed twin code (`_tmp/bump-<short>/update.txt`)
  while it builds.
  - It runs everything the twin can break: the proofs, axiom guards and Theorem 1, `checker.s` and `pins.bin`
    against their generators, citations (`--strict`), pins, reasons, imports, warnings, and `diff-e2e.py` on all
    fixtures, new ones included (4 s).
  - Not needed, because the binary is the same: a con-ron build and `--refs`, other worker counts, `tests/corners`,
    `make check`, measurements. The census is a progress report: it waits for the next sync that ports code. Nor
    `gates.sh --all`, before or after. If the brief asks for any of these, point to this paragraph first.
  - If it refuses or a gate fails, code has to change: `git restore .`, then step 2.
  - A comment of ours that names renamed twin code is fixed and committed before the bump: a comment edit
    after it means a second build. The commit message is the record, no journal file. Then step 5 without the
    con-ron copy.

## Process rules
- Worktrees and large files go in `_tmp/` (tmpfs and a memory cap). Use `git -C <dir>` and stage by explicit
  path. Create a worktree with `scripts/new-worktree.sh <path-under-_tmp/wt> [<rev>]`: it symlinks `_tmp`
  and `.lake/packages` in from the main tree, so the worktree shares the Kraken checkout and the project-wide
  Lake artifact cache (DESIGN.md, "The shared Lake artifact cache"). **Build with `scripts/lake build …`, never
  plain `lake`**: the wrapper points `LAKE_CACHE_DIR` at the shared cache; plain `lake` falls back to the
  toolchain's own cache directory, a different mount in the sandbox that copies instead of hard-linking. Start
  a fresh worktree with no `.lake/build` and let the cache restore it (seconds, ~0 bytes of disk) — do not copy
  a built `.lake/build` in by hand, that was last resort before the cache existed. The wrapper also WRITES every build to the cache (default since 2026-10-22), so each module elaborates once for the whole project; no separate reseeding step is needed. **Do not edit, check out, merge or regenerate `.lean` files in a worktree while a build runs in it** (DESIGN.md, "Cache incident"): Lake hashes a source when the build starts and compiles it later, so the result can be an olean of a different text. The wrapper detects it, publishes nothing, deletes the affected modules' build state and exits non-zero (3 if Lake itself succeeded) — then just rerun. It also serialises builds within one worktree. To keep a build out of the cache use `LAKE_ARTIFACT_CACHE=false scripts/lake` (it still reads the cache), not plain `lake`. Before each build the wrapper also drops any module whose local outputs differ from what the shared cache has for the same input, so every worktree computes the same input hashes as the queue (DESIGN.md, "Cache misses between worktrees"). Remove your worktree when done.
- Every checker run gets a `timeout`. Never use `ulimit -v`. Never wait on or kill processes by name pattern.
- Never push. Commits end with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.
- This is the full project now, built top-down: `sorry` on master is fine (e.g. stubs for callees not yet
  proved), but list each one in DESIGN.md. No new axioms, no dead code, and no reference copies of old code
  proved equal to new.
- **Speed over ceremony.** Green field: an occasionally broken master is acceptable if it is noticed and fixed
  quickly. Before merging, build the targets you touched and their direct dependents, not everything.
- **Fan-out.** A lane may hand sub-tasks to helper agents when the split is clean, for example proving theorems
  whose statements are already fixed. Keep it shallow: at most about 3 helpers at a time. Larger independent
  work should become a top-level lane, so the coordinator can see it. Name helper worktrees
  `<lane>-<suffix>`. A helper's brief states its reply address (the lead's agent id) and the
  files it owns; helpers message only their lead, never the coordinator. A lane cannot see its own agent id: the coordinator sends it to the lead right after launch; a lead that has not received it asks the coordinator before starting helpers.
- **Commit work in progress often.** Commit to your own branch at least every ~30 minutes and before every long build, even if it doesn't build yet (WIP commits are fine; squash nothing). Machine restarts and rate limits have lost uncommitted work twice. Landing on master can stay less frequent, but keep landings small: one function family or one fix per landing.
- **Worktrees and disk:** every worktree carries a ~2.5 GB `.lake` build. A lane keeps at most one worktree of its own plus one per running helper; remove a helper's worktree (`git worktree remove`; the branch may stay) as soon as the helper has landed or stopped, and scratch/base worktrees as soon as their measurement is done. The disk is shared: keep no duplicates or finished intermediates, but there is no fixed size limit.
- **Waiting on background work:** wait on the job you started (run the job itself with `run_in_background`, or `wait $PID`, or a sentinel/output file it writes at the end). Never wait with `until ! pgrep -f "<pattern>"`: the waiting shell's own command line contains the pattern, so it never ends (and other lanes run the same scripts). Lane tierarr idled 2 h this way (2026-10-24).
- **New files are modules** (lane modconv, `docs/design/modconv.md`): `module`, then `public import X`
  when the file's statements or definitions mention `X`'s names, plain `import X` when only proofs
  use them (`scripts/shake.py --proposals` lists the imports that can drop their `public`), then
  `@[expose] public section` (definitions keep their bodies for importers that unfold, `decide` or
  `rfl` through them). A proof is never exported, so an edit inside a proof rebuilds only its own
  module; a changed statement or definition rebuilds every module that reaches it through
  `public import`s. A lemma no other file uses can be `private` (adding one then rebuilds nothing
  else). An elaborator's code is `meta def`; a file that evaluates code at elaboration time
  (`#guard`, `#eval`, `prog_wf`, `asm_lit`, `chk_lk`, …, or `lean --run`) also has `meta import X` for
  the modules whose code it runs. To unfold a definition its module does not expose (con-ron's
  bridge, con-leche, Lean's core library) write `import all` of that module (`import all
  Init.Data.List.Control` for `List.allM`, `import all Init.Data.Repr` for `toString` on a number).
  Generated files get their header from `scripts/lean_module.py`.
  **L functions are `@[no_expose]`** (lane lcutoff, `docs/design/lcutoff.md`): every `def f : FunDecl`
  (and every schema-generic `def fooG (S : …) : FunDecl`), so an edit of its body rebuilds only the
  modules that `import all` its module, the `meta` importers, and what the changed compiled program
  reaches, not the public import closure. A proof that unfolds an L function of another module
  (`simp only [callFn, fooL]`, an `l_model` group with it, `decide` or `rfl` over its body, a
  whole-program kernel check over `checkerProg`) writes `import all` of that module (the generators
  take the list from `lean_module.body_modules`); an equation about an L function is
  `theorem … := by rfl`, not `:= rfl` (an exported `rfl` theorem is checked in the public view).
- **Generated over hand-written models:** convert a hand-written `…W` model and its spec to `l_model` wherever the generator can express it, even when the module gets somewhat slower: fewer manual models and proofs win over build time (a sync re-walks every hand-written model it touches). Only an egregious regression blocks a conversion, and then the fix is to the generated model or the proofs about it, not keeping the hand-written one.
- **Memory hygiene for new modules:** first elaborate a new or heavily changed module alone (`lake env lean F.lean`) under an RSS guard of ~6 GB, then `lake build`. Never pass `by decide +kernel` (or `decide` on string/list lookups) inline as an argument over program-sized data: state it as its own small lemma (`simp only [defs]; decide`) or use per-function lookups (ProgHas, prog_wf). Past offenders: whole-program Prog.wf (19 GB), CoreErec (20 GB), LoopCore (16 GB), StageInst1 (17 GB, inline `∀ b ∈ instA, b < 64`). Also: many chained `(c + k).toNat = c.toNat + k` hypotheses in context make every later `omega` exponential (CIReadRefCaps, >15 GB): don't state them; use `off_omega` or `simp (disch := omega) only [off_toNat]` from `ConAgua/L/WordOff.lean` (natsurvey.md §4), or keep one `∀` fact.
- **e2e in a worktree:** run `scripts/e2e.py --latest ''` (or `--no-perf`), so a branch run does not overwrite the shared baseline `_tmp/e2e/latest/results.json` (only the census watcher refreshes it, from master).
- **Emergency fixes: when the coordinator says a fix landed (e.g. a memory hog, like erecfix: IndCore/CoreErec from ~22 GB to ~3 GB), merge master before your next build.** Otherwise merging only before landing is fine. A coordinator watchdog (`_tmp/memwatch.sh`) kills any single `lean` process above 16 GB.
- **Landing goes through the merge queue** (below, "Landing"). Never run `git merge` in the main checkout by hand, and never edit files there. `docs/velocity.csv` uses git's union merge driver (`.gitattributes`), so appended lines never conflict: just append your line, don't reorder or rewrite the file.
- **Program well-formedness:** prove every `Prog.wf … = true` with `L.Compiler.Prog.wf_of_wfFast` (Compiler/WFFast.lean), never with `decide +kernel` on `Prog.wf` directly: on a large program the slow check takes tens of GB of memory.
- **The committed assembler file `checker.s`** (lane asmfile, docs/design/asmfile.md): the final theorems are about this file as the trusted parser reads it (`include_asm`, `ConAguaAsm/Checker.lean`), and `checkerFile_eq` checks it against the compiler's output. After changing L code of the checker (and `scripts/checker_prog.py`), the compiler or the entry stub, in this order: `scripts/checker_prog.py` (writes `Checker/Prog*.lean`), `scripts/lake build` (rebuilds `ProgI`; `asm_file.py` and `core_fns.py` refuse stale oleans), then `python3 scripts/asm_file.py` (4 s once built; it builds the `ProgI` chain itself unless `--no-build`) and commit `checker.s` with the change. A stale file fails the build at `checkerFile_eq` (naming the first differing function), so the `build` gate rejects it; `asm_file.py --check` also reports it without rewriting the file (the gate `asm-file`, run for a bump). The gate `check-asm` (`scripts/check-asm.sh`, about 10 s) checks that `as`/`objdump` encode every instruction of `checker.s` as Kraken's semantics reads it; a new instruction form in the trusted parser needs it green. A merge conflict in `checker.s` is resolved by regenerating it, never by hand (the merge queue does this itself). `asm_file.py` also writes (and `--check` compares) `pins.bin`, the pin data `main.c` embeds (`romgen pins.bin 4`); regenerate it after a change to the startup data or a twin bump. The binary itself is `make` (`Makefile`: `main.c` + `checker.s` + `pins.bin`, plain `cc`, no Lean).
- **Globals and records (lane lfeat).** New L code uses named globals (not new `CTL` slots) for counters, tops, flags and epochs, and record syntax `R[i].f` for struct-of-arrays fields. Existing code migrates only opportunistically: when a lane touches `StoreLib`/`MemoLib` anyway, let the schema's count/stamp slot be a global as well as a `CTL` index, then move tables/memos one at a time. The cross-cutting slots (`CTL[0]` pool top, `CTL[1]` scratch flag, `CTL[62]` scratch epoch, `CTL[136]` spine top) stay as they are.
- **Design journal: one file per lane.** Write your decisions, measurements and findings to `docs/design/<lane>.md` (the coordinator creates it before you branch); never edit other lanes' journal files, and do not extend the top-level `DESIGN.md` (frozen history). Shared tables (`docs/deviations.md`, the memory map) are edited only for your own rows.
- **Verdict checks.** `scripts/diff-e2e.py` is the only verdict check (`scripts/bench.py` is for performance
  work and no longer has a verdict mode). For intermediate checks (after a merge, between steps) run it
  plain: the shipped `./checker` on 628 fixtures against con-leche's expected verdicts, about a minute
  (`--parallel 16`). Once, before the final landing of a change to L code, the compiler, the stubs or
  `main.c`, run the full comparison, `scripts/diff-e2e.py --refs --parallel 16`: the same, plus con-ron
  and con-ron-lean-twin on every fixture (REFDIFF where their accept/not-accept differs from the checker's). The
  references' verdicts are cached in `_tmp/bench/verdict-cache/` (keyed by fixture hash and reference
  binary hash), so after the first run on a given twin sync it costs about one minute too (measured:
  57 s warm, 4-5 minutes cold, load ~240); `--no-cache` forces a fresh reference run. Do not run it
  again after a merge that brings in only unrelated changes.
- **Velocity log.** Every lane, at every landing, appends one line to the main checkout's `_tmp/velocity.csv` (absolute path `/home/joachim/p/con-agua/_tmp/velocity.csv`, not in the repository; append, never commit it):
  `date,lane,model,work_min,overhead_min,note`. `work_min` is time spent on the actual task (design, code,
  proofs). `overhead_min` is the merge red tape: merging master, waiting on builds, re-running tests, fixing
  merge fallout, cleanup. Measure with `date` timestamps, not guesses. The note says what landed.
- Parallel lanes each own explicit files. Before adding a lemma, grep for an existing one. A lane that started
  before others landed merges `master` into itself before landing.
- **Deviations from the twin.** L is a close twin of con-ron. Any place where L does something else
  than its twin (aborts where the twin continues, other than fuel and fixed capacities; a
  simplified algorithm; a missing arm; an unmirrored cache; a "for now") gets a row in
  `docs/deviations.md`, under `## Temporary` (we intend to fix it) or `## Deliberate` (by design,
  stays; say why) (where, what the twin does, what L does, effect, owner, proposed fix) in the
  commit that introduces it, and when a Temporary row is fixed it moves to `## Fixed` as a one-line bullet. The
  coordinator reviews the list at each batch of landings and assigns the open rows.
- Write in DESIGN.md (a journal: decisions, measurements, findings). Never use "load-bearing" or "licenses" in
  prose.

## Landing
Lanes do not merge into master: they **submit** a gated branch to the merge queue, and the queue agent
(`scripts/mq-agent.md`) lands it with scripted steps. One table decides which gates a change needs,
`scripts/gate_select.py` (documented there), for the lane and the queue alike.
1. **Merge master into your branch once**, then **gate in your worktree**: `scripts/gates.sh` (path-selected:
   the steps your change since master can affect: the cheap checks always, `build` only for Lean
   sources, the lakefile, the manifest or checker.s, the closure `--check`s only when their inputs changed, `e2e`
   only for main.c, checker.s or pins.bin; `--list` shows the selection and why, `--all` runs everything).
   With `build` comes `warnings` (`scripts/lean_warnings.py`): it fails on any Lean warning in the .lean
   files your branch changed, modules restored from the shared cache included, whose
   warnings a build log never shows: it reads each module's log from its trace, from the log store
   `scripts/lake` keeps beside the cache (`_tmp/lake-cache-v2/logs/`), or, if neither has it, elaborates
   the file once (`lake lean`, and stores that log). CI fails on any warning, so fix them before submitting
   (`scripts/fix-lean-warnings.py` does the mechanical kinds from the step's log).
   A green run on a clean tree stamps the commit: when the queue's merge is exactly that tree (you merged
   the current master), the queue reruns only the cheap steps; otherwise its build is incremental (cache
   hits except for modules both sides affect).
   Commit everything.
2. **Submit**: `scripts/submit.sh <your worktree> "<one-line note>"` (it refuses a dirty tree or a branch more than 15
   landings behind master). From now on do not commit to that branch or re-merge master into it,
   even if master moves: the queue merges the submitted commit onto the master of its time and re-gates
   only what that merge can touch.
3. **Wait**: `scripts/mq-wait.sh <branch>`, run with `run_in_background: true` (it blocks on the queue's
   status file, at most 4 h, and says when the queue looks stuck). Exit 0: landed, append your
   velocity line. Exit 1: bounced, with the reason and the log: fix it (for a conflict, merge master
   first), gate, commit, submit again. Exit 2 or 3: the queue is stuck or not running; tell the
   coordinator. Do not poll master, the queue file or `mq-status.sh` in a loop.
- **Wide changes.** A change to a core type, a shared library or a tactic that other lanes' work builds on
  is submitted as its own small entry with `--wide` (landed alone, every gate) and announced to the
  coordinator, who holds the dependent entries (`python3 scripts/mq.py hold <branch>`) until it has landed.
- **What the queue fixes itself** (mechanical, otherwise it bounces): lines appended on both sides at
  the same place, the generated files (`ConAgua/Checker/{Prog,ProgTab,ProgNrt,ProgSkt,ProgWf,Asm,AsmPart*}.lean` by `scripts/checker_prog.py`,
  `checker.s`/`pins.bin` by `scripts/asm_file.py`: regenerated when both sides changed them),
  and link anchors whose cited text only moved (`scripts/relink.py`; never text that changed).
- **The queue's state**: `scripts/mq-status.sh` (the waiting entries, the entry in progress and its age,
  recent results); per-entry timings (queue wait, merge, gates) and the gate build's compiled module count (`built`, i.e.
  cache misses) in `_tmp/mq-log.csv`, logs under `_tmp/mq/logs/`.
- **`scripts/land.sh` is coordinator only**: the fallback when the queue agent is not running (it takes
  `_tmp/land.lock`, which the queue also takes for its fast-forward, so the two never interleave).

## Documents
- **`README.md` is the maintainer's**, human-written. An agent may turn an existing code name into a
  link and repoint a link that rotted; no other character of it changes. Anything it should say
  differently is reported, not written.
- **`OVERVIEW.md` and `README.md` state current facts**: no task numbers, no lane names, no history,
  no "now"/"since". History belongs in DESIGN.md and the lane journals (`docs/design/`). OVERVIEW.md
  does not mention the progress gist or other coordinator infrastructure.
- **User-facing files** (OVERVIEW.md, README.md, `main.c`'s usage text, the Makefile) **never refer
  to PLAN.md, DESIGN.md, the lane journals (`docs/design/*`) or lane names**, neither in prose nor in
  links. State the fact itself, link code, tests or committed data instead, and put measurements in
  the document itself (with date, revision and conditions). `docs/deviations.md` may be linked: it
  is a reference list, not a plan or journal.
- **Every nontrivial claim is linked to the exact lines** that back it:
  `https://github.com/leanprover/con-agua/blob/master/<path>#L<a>-L<b>` (the prefix is `BASE` at the
  top of `scripts/overview-links.sh`; change it there and in the documents together). Files without
  a line range are relative links (`[docs/deviations.md](docs/deviations.md)`). Numbers come from a
  measurement or the code, never from memory.
- **The link gate** `scripts/overview-links.sh` (no build, milliseconds; the `links` gate, always run) copies every line-anchored link's lines into `scripts/overview-links-expected.txt`
  and fails when they move or change. When it fails in your worktree: re-read each
  paragraph that cites a changed range, fix the anchor (moved) or the prose (changed), run
  `scripts/overview-links.sh --update`, and commit the expectation with your change. Never update
  the expectation without reading the paragraphs.
- **OVERVIEW.md §3 (Performance) is updated only by `scripts/perf-overview.py --write`** (the
  coordinator, after big performance changes land, on a quiet machine: load below 20; about 10
  minutes; it refuses a busy machine or a dirty checkout without `--force`). It rewrites the blocks
  between the `<!-- perf-overview: begin/end … -->` markers and leaves the prose around them alone;
  never edit numbers inside the markers by hand, and keep hard numbers out of the prose outside
  them. `--dry-run` prints the plan, `--only init|threads|others` and `--rounds N` cut a run down;
  every run also writes `_tmp/perf-overview/<rev>.{md,json}`.
- Spots marked `<!-- update after <lane> -->` in OVERVIEW.md describe code a running lane is about to
  change; that lane (or the coordinator) refreshes them when it lands.
