module

public import ConAgua.Arena.JobStart

@[expose] public section

/-!
# The sequential compared run's `check_jobs` calls, both outcomes (lane compare2, the sJ variant)

A phase of the sequential compared run is one `check_jobs(0, k)` call over every record, from a
memory in the job relation. `checkJobs_refX` refines it to the twin's `checkJobList` in order,
given con-ron's fold invariant at each job's view from the jobs before it:

* the invariant comes from the twin's jobs before it (`seq_fold`, `Arena/PoolJobs.lean`), from a
  worker's state of the pool's driver state; the end state is one again (`seq_worker`).
* `cq_jobsOk`, `cq_jobsErr`: a returning call is the twin's list accepting (with the job relation
  and the record pool's growth at the end), a failing one the twin's list failing with its class.
-/

namespace L.Checker

open L L.Arena
open ConRon.Arena ConRon.Bridge

local notation "V" => ConLeche.CheckMode.verified

section jobs

variable {pins : List INatOpPinSet} {pinsP : List ConLeche.NatOpPinSet}
  {dn : NIdx → Option ConLeche.Name} {ds : Array IDeclaration} {p : Prog} {J : Option ISolution}
  {I : IStreamIndex} {a₀ : AState}

/-- **A returning `check_jobs(0, hi)` over every record is the twin's jobs in order accepting**
(`checkJobs_refX`), from a memory in the job relation, given the fold invariant before each job:
the job relation at the end and the record pool grown. -/
theorem cq_jobsOk (hP : JobProg pins dn ds p) (hFD : FrontDecls ds) (hLD : DeclsLpsDn dn ds)
    (hdn : DnPers dn) (hpp : PersPinSets pins)
    (hden : ∀ x ∈ ds.toList, PersDecl x ∧ ∃ d, Frontend.denoteDecl a₀.store x = some d)
    (hPD : PinsDenote a₀.store pins pinsP) (hrec : JobSpec pins pinsP J a₀)
    (hcrs : CrsFor pins dn ds p J) {hi : Word} (hhi : hi.toNat = ds.size)
    {n : Nat} (hn : n ≤ 2 ^ 62) {m : Mem} {a : AState} (hR : JobPost pins dn ds J I a₀ m a)
    (hfold : ∀ (t : Nat) (a' : AState), t < ds.size →
      checkJobList V pins J I ds (List.range' 0 t) a = .ok (.ok (), a') →
      ∃ env, FoldOK ConAgua.lim env (I.view t) (AM.st enterScratch a'))
    {r : List Word} {m' : Mem} (hc : callE p n "check_jobs" [0, hi] m = .ok (r, m')) :
    ∃ a', checkJobList V pins J I ds (List.range ds.size) a = .ok (.ok (), a') ∧
      JobPost pins dn ds J I a₀ m' a' ∧ ArrExt (erecP m) (erecP m') := by
  have h := checkJobs_refX (j := 0) (hi := hi) hP hFD hLD hdn hpp hden hPD hrec hcrs (by omega) hn hR
    (fun t a' _ h2 h3 => by
      simp only [UInt64.toNat_zero, Nat.sub_zero] at h2 h3
      exact hfold t a' (by omega) h3)
  obtain ⟨s', hs', -, hOk⟩ := RefC.run_ok (s₀ := ⟨m, Locals.init []⟩)
    (checkJobs_specE p hP.check_jobs n ⟨m, Locals.init []⟩ 0 hi) h hc
  obtain ⟨a', h1, h2, h3⟩ := hOk
  simp only [UInt64.toNat_zero, Nat.sub_zero, hhi, ← List.range_eq_range'] at h1
  exact ⟨a', h1, by rw [← hs']; exact h2, by rw [← hs']; exact h3⟩

/-- **A failing `check_jobs(0, hi)` over every record is the twin's jobs in order failing**
(`checkJobs_ref`) with the error's class, from a memory in the job relation, given the fold
invariant before each job and `check_decl`'s program facts. -/
theorem cq_jobsErr (hP : JobProg pins dn ds p) (hFD : FrontDecls ds) (hLD : DeclsLpsDn dn ds)
    (hdn : DnPers dn) (hpp : PersPinSets pins)
    (hden : ∀ x ∈ ds.toList, PersDecl x ∧ ∃ d, Frontend.denoteDecl a₀.store x = some d)
    (hPD : PinsDenote a₀.store pins pinsP) (hrec : JobSpec pins pinsP J a₀)
    (hcrs : CrsFor pins dn ds p J) (hG : JobGJ pins dn ds p J) {hi : Word} (hhi : hi.toNat = ds.size)
    {n : Nat} (hn : n ≤ 2 ^ 62) {m : Mem} {a : AState} (hR : JobPost pins dn ds J I a₀ m a)
    (hfold : ∀ (t : Nat) (a' : AState), t < ds.size →
      checkJobList V pins J I ds (List.range' 0 t) a = .ok (.ok (), a') →
      ∃ env, FoldOK ConAgua.lim env (I.view t) (AM.st enterScratch a'))
    {e : Err} (hc : callE p n "check_jobs" [0, hi] m = .error e) :
    ErrClaimV (checkJobList V pins J I ds (List.range ds.size)) a e := by
  have h := checkJobs_ref (j := 0) (hi := hi) hP hFD hLD hdn hpp hden hPD hrec hcrs (by omega) hn hR
    (fun t a' _ h2 h3 => by
      simp only [UInt64.toNat_zero, Nat.sub_zero] at h2 h3
      exact hfold t a' (by omega) h3)
  have h' := RefC.run_err (s₀ := ⟨m, Locals.init []⟩)
    (checkJobs_specE p hP.check_jobs n ⟨m, Locals.init []⟩ 0 hi)
    (fun e h0 => ErrClaimV.of_cls0 h0) trivial hG h hc
  simpa only [UInt64.toNat_zero, Nat.sub_zero, hhi, ← List.range_eq_range'] using h'

/-- **An accepting list from a state that enters alike**, with the end states entering alike. -/
theorem checkJobList_ok_sameEnter {J : Option ISolution} {l : List Nat} {a b a' : AState}
    (h : SameEnter a b) (hl : checkJobList V pins J I ds l a = .ok (.ok (), a')) :
    ∃ b', checkJobList V pins J I ds l b = .ok (.ok (), b') ∧ SameEnter a' b' := by
  rcases l with _ | ⟨t, rest⟩
  · cases hl; exact ⟨b, rfl, h⟩
  · exact ⟨a', by rw [← checkJobList_sameEnter h (by simp)]; exact hl, SameEnter.refl _⟩

/-- **The fold invariant before each job carries over to a state that enters alike.** -/
theorem fold_sameEnter {J : Option ISolution} {a b : AState} (h : SameEnter a b)
    (hf : ∀ (t : Nat) (b' : AState), t < ds.size →
      checkJobList V pins J I ds (List.range' 0 t) b = .ok (.ok (), b') →
      ∃ env, FoldOK ConAgua.lim env (I.view t) (AM.st enterScratch b')) :
    ∀ (t : Nat) (a' : AState), t < ds.size →
      checkJobList V pins J I ds (List.range' 0 t) a = .ok (.ok (), a') →
      ∃ env, FoldOK ConAgua.lim env (I.view t) (AM.st enterScratch a') := by
  intro t a' ht hl
  obtain ⟨b', hb, hs⟩ := checkJobList_ok_sameEnter h hl
  rw [hs.st]
  exact hf t b' ht hb

end jobs

end L.Checker
