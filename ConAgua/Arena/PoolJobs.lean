module

public import ConAgua.Arena.Jobs

@[expose] public section

/-!
# The pool's induction at the L level

con-ron's `pooled_run` (Bridge/Checker/Pooled.lean) turns workers' accepted job lists into a run of
con-leche's specification (`CheckRun`), with a solution or none. At the L level the twin's lists are
not given: a worker's memory-level runs return, and a run refines the twin's `recordJob` only where
con-ron's fold invariant `FoldOK` holds at the job's view, which needs every job below it accepted
(in any worker). `pool_prefix` does the induction over positions, up to a position `n`: workers'
runs, each step refining `recordJob` under `FoldOK` (`hstep`), with claims increasing in each worker
and covering the positions below `n` (the prefix below a failing job), give the specification's
runs to every position up to `n` (`RunTo`). `pool_twin` adds every worker's list accepted by the
twin's `checkJobList`, `pool_twinE` where each worker ends. Each worker has its own start, a
worker's state of the driver state: in a threaded compared run the challenge's jobs start where the
solution's ended. `seq_prefix` is the same for the twin's jobs in order.

The worker's L-level state is abstract (`σ`, the relation `Rel`, the step `Call`): the threads'
entry 2 (one call per job) and the sequential `check_jobs` loop (one `record_job` call per job)
both instantiate it.
-/

open ConRon.Arena ConRon.Bridge

namespace L.Arena

local notation "V" => ConLeche.CheckMode.verified

/-- **A chain of steps with its end**: steps over the positions `l` from `r`, ending in `r'`. -/
inductive JobChainE {σ : Type} (Run : Nat → σ → σ → Prop) : σ → List Nat → σ → Prop
  | nil (r : σ) : JobChainE Run r [] r
  | cons {k : Nat} {r r' r'' : σ} {l : List Nat} : Run k r r' → JobChainE Run r' l r'' →
      JobChainE Run r (k :: l) r''

theorem JobChainE.chain {σ : Type} {Run : Nat → σ → σ → Prop} :
    ∀ {r : σ} {l : List Nat} {r' : σ}, JobChainE Run r l r' → JobChain Run r l
  | _, _, _, .nil r => .nil r
  | _, _, _, .cons h hc => .cons h hc.chain

/-- A chain has an end. -/
theorem _root_.ConRon.Bridge.JobChain.toE {σ : Type} {Run : Nat → σ → σ → Prop} {r : σ} {l : List Nat}
    (hc : JobChain Run r l) : ∃ r', JobChainE Run r l r' := by
  induction hc with
  | nil r => exact ⟨r, .nil r⟩
  | cons h _ ih => exact let ⟨r', h'⟩ := ih; ⟨r', .cons h h'⟩

/-- A chain's prefix is a chain. -/
theorem JobChain.append_left {σ : Type} {Run : Nat → σ → σ → Prop} :
    ∀ {l₁ l₂ : List Nat} {r : σ}, JobChain Run r (l₁ ++ l₂) → JobChain Run r l₁
  | [], _, r, _ => .nil r
  | _ :: _, _, _, .cons h hc => .cons h (JobChain.append_left hc)

section pool

variable {pins : List INatOpPinSet} {pinsP : List ConLeche.NatOpPinSet}
  {ds : Array IDeclaration} {dsP : List ConLeche.Declaration} {I : IStreamIndex} {s₁ : AState}
  {J : Option ISolution} {S : Option ConLeche.Solution}
  {σ : Type} (Rel : σ → AState → Prop) (Call : Nat → σ → σ → Prop)

/-- What the pool's induction takes: the driver state's facts (as con-ron's `job_spec`), with a
solution or none, and a worker's step `Call k` refining `recordJob` of record `k` wherever `FoldOK`
holds at its view. -/
structure PoolHyps : Prop where
  hrec : RecordSpec ConAgua.config.toCheckConfig pins pinsP J S
  hpp : PersPinSets pins
  hpinsOK : PinsOK s₁
  hpersPins : PersPins s₁
  hlim : s₁.pins.maxNatSize = ConAgua.lim
  hal : s₁.pins.allowAxioms = false
  hpins : PinsDenote s₁.store pins pinsP
  hsol : SolRel s₁.store J S
  hpd : ∀ x ∈ ds.toList, PersDecl x
  hlen : dsP.length = ds.size
  hden : ∀ (i : Nat) (hi : i < ds.size), ∃ hi' : i < dsP.length,
    Frontend.denoteDecl s₁.store ds[i] = some dsP[i]
  hI : IndexDenotes s₁.store I (ConLeche.Cached.buildIndex false dsP.toArray)
  hpI : PersIFBase I.base
  hstep : ∀ (k : Nat) (r r' : σ) (a : AState) (hk : k < ds.size), Rel r a → Call k r r' →
    (∃ env, FoldOK ConAgua.lim env (I.view k) (AM.st enterScratch a)) →
    ∃ a', recordJob V pins J I k ds[k] a = .ok ((), a') ∧ Rel r' a'

variable {Rel Call}

/-- **`FoldOK` at a job's start**, from a worker's state at a position there is a run to (con-ron's
`view_foldOK` at the scratch state, as in `job_spec`). -/
theorem PoolHyps.foldOK (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call) {a : AState} {k : Nat} (hk : k < ds.size)
    (hP : RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 k) (hw : WorkerOK s₁ a) :
    ∃ env, FoldOK ConAgua.lim env (I.view k) (AM.st enterScratch a) := by
  rw [show AM.st enterScratch a = AState.mk a.store.enableScratch Memos.empty a.caches a.pins from rfl]
  have hI := H.hI
  rw [← ConAgua.config_installs S] at hI
  exact ⟨_, view_foldOK H.hpinsOK H.hpersPins hI H.hpI (by rw [H.hlen]; exact Nat.le_of_lt hk)
    hP.1 hP.2.1 H.hlim ⟨EStore.enableScratch_wf hw.state.wf⟩
    (hw.pext.trans (PExt.enterScratch hw.state.wf)) (CacheOK.of_empty hw.caches) hw.pins⟩

/-- **An accepted job extends the run** and leaves a worker's state (con-ron's `job_spec`). -/
theorem PoolHyps.job (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call) {a a' : AState} {k : Nat} (hw : WorkerOK s₁ a)
    (hk : k < ds.size) (hP : RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 k)
    (hj : recordJob V pins J I k ds[k] a = .ok ((), a')) :
    WorkerOK s₁ a' ∧ RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 (k + 1) := by
  obtain ⟨hk', hdk⟩ := H.hden k hk
  obtain ⟨hw', env', hd⟩ := job_spec H.hrec H.hpp H.hpinsOK H.hpersPins H.hpins H.hlim
    (H.hal.trans (ConAgua.config_installs S).symm) H.hsol H.hpd (by rw [ConAgua.config_installs]; exact H.hI) H.hpI hw hk hk' hdk hP hj
  exact ⟨hw', hP.step rfl (Nat.zero_le _) hk' hd⟩

/-- **A worker's chain with its end, refined**: from a related worker's state, a chain of steps at
positions there are runs to is the twin's `checkJobList` accepting, ending in a worker's state
related to the chain's end, and there is a run past each of its records. -/
theorem pool_walkE (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call) :
    ∀ (l : List Nat) (r r' : σ) (a : AState), Rel r a → WorkerOK s₁ a → JobChainE Call r l r' →
      (∀ x ∈ l, x < ds.size ∧ RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 x) →
      (∃ a', checkJobList V pins J I ds l a = .ok (.ok (), a') ∧ Rel r' a' ∧ WorkerOK s₁ a') ∧
      ∀ x ∈ l, RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 (x + 1) := by
  intro l
  induction l with
  | nil =>
    intro r r' a hr hw hc _
    cases hc
    exact ⟨⟨a, rfl, hr, hw⟩, fun x hx => absurd hx (by simp)⟩
  | cons t rest ih =>
    intro r r'' a hr hw hc hl
    cases hc with
    | @cons _ _ r' _ _ hcall hrest =>
      obtain ⟨htk, hPt⟩ := hl t List.mem_cons_self
      obtain ⟨a', hj, hr'⟩ := H.hstep t r r' a htk hr hcall (H.foldOK htk hPt hw)
      obtain ⟨hw', hP'⟩ := H.job hw htk hPt hj
      obtain ⟨⟨a'', hl', hr'', hw''⟩, hds⟩ :=
        ih r' r'' a' hr' hw' hrest fun x hx => hl x (List.mem_cons_of_mem _ hx)
      refine ⟨⟨a'', by rw [checkJobList_cons_ok htk hj]; exact hl', hr'', hw''⟩, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hP'
      · exact hds x hx'

/-- **The pool's induction up to `n`** (con-ron's `pooled_run`, at the L level): workers, each a
start (a worker's state of the driver state, related) and a chain of steps (`ths`), with claims
increasing in each worker and covering the positions below `n`, give a run of the specification to
every position up to `n`. -/
theorem pool_prefix (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call)
    (ths : List (σ × AState × List Nat)) (hstart : ∀ t ∈ ths, Rel t.1 t.2.1 ∧ WorkerOK s₁ t.2.1)
    (hchain : ∀ t ∈ ths, JobChain Call t.1 t.2.2) (hinc : ∀ t ∈ ths, t.2.2.Pairwise (· < ·))
    (n : Nat) (hn : n ≤ ds.size) (hcov : ∀ k < n, ∃ t ∈ ths, k ∈ t.2.2) :
    ∀ k ≤ n, RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 k := by
  have main : ∀ k, k ≤ n → ∀ t ≤ k, RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 t := by
    intro k
    induction k with
    | zero =>
      intro _ t ht
      obtain rfl : t = 0 := by omega
      exact .zero dsP
    | succ k ih =>
      intro hk t ht
      rcases Nat.lt_or_ge t (k + 1) with htk | htk
      · exact ih (by omega) t (by omega)
      obtain rfl : t = k + 1 := by omega
      have hbelow := ih (by omega)
      have hks : k < ds.size := by omega
      obtain ⟨th, hth, hkw⟩ := hcov k (by omega)
      obtain ⟨pre, post, he⟩ := List.append_of_mem hkw
      have hpw := hinc th hth
      rw [he] at hpw
      have hpre : ∀ x ∈ pre, x < k := fun x hx =>
        (List.pairwise_append.mp hpw).2.2 x hx k List.mem_cons_self
      have hc : JobChain Call th.1 (pre ++ [k]) := by
        have := hchain th hth
        rw [he, show pre ++ k :: post = (pre ++ [k]) ++ post by simp] at this
        exact JobChain.append_left this
      obtain ⟨r', hc'⟩ := hc.toE
      obtain ⟨-, hds⟩ := pool_walkE H (pre ++ [k]) th.1 r' th.2.1 (hstart th hth).1 (hstart th hth).2 hc'
        fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · have := hpre x hx
            exact ⟨by omega, hbelow x (by omega)⟩
          · obtain rfl := List.mem_singleton.mp hx
            exact ⟨hks, hbelow x (Nat.le_refl _)⟩
      exact hds k (by simp)
  exact fun k hk => main n (Nat.le_refl _) k hk

/-- **The pool, each worker with its end**: workers, each a start (a worker's state of the driver
state, related) and a chain with its end, claims increasing, in range and covering: every worker's
list accepted by the twin's `checkJobList` from its start, ending in a worker's state related to the
chain's end. -/
theorem pool_twinE (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call)
    (ths : List (σ × AState × List Nat × σ)) (hstart : ∀ t ∈ ths, Rel t.1 t.2.1 ∧ WorkerOK s₁ t.2.1)
    (hchain : ∀ t ∈ ths, JobChainE Call t.1 t.2.2.1 t.2.2.2)
    (hinc : ∀ t ∈ ths, t.2.2.1.Pairwise (· < ·)) (hrange : ∀ t ∈ ths, ∀ k ∈ t.2.2.1, k < ds.size)
    (hcov : ∀ k < ds.size, ∃ t ∈ ths, k ∈ t.2.2.1) :
    ∀ t ∈ ths, ∃ a', checkJobList V pins J I ds t.2.2.1 t.2.1 = .ok (.ok (), a') ∧
      Rel t.2.2.2 a' ∧ WorkerOK s₁ a' := by
  have main := pool_prefix H (ths.map fun t => (t.1, t.2.1, t.2.2.1))
    (fun t ht => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact hstart u hu)
    (fun t ht => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact (hchain u hu).chain)
    (fun t ht => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact hinc u hu) ds.size (Nat.le_refl _)
    (fun k hk => by
      obtain ⟨t, ht, hkt⟩ := hcov k hk
      exact ⟨_, List.mem_map_of_mem ht, hkt⟩)
  intro th hth
  exact (pool_walkE H _ _ _ _ (hstart th hth).1 (hstart th hth).2 (hchain th hth)
    fun x hx => have := hrange th hth x hx; ⟨this, main x (by omega)⟩).1

/-- **The pool**: `pool_twinE` without the ends. -/
theorem pool_twin (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call)
    (ths : List (σ × AState × List Nat)) (hstart : ∀ t ∈ ths, Rel t.1 t.2.1 ∧ WorkerOK s₁ t.2.1)
    (hchain : ∀ t ∈ ths, JobChain Call t.1 t.2.2) (hinc : ∀ t ∈ ths, t.2.2.Pairwise (· < ·))
    (hrange : ∀ t ∈ ths, ∀ k ∈ t.2.2, k < ds.size) (hcov : ∀ k < ds.size, ∃ t ∈ ths, k ∈ t.2.2) :
    ∀ t ∈ ths, ∃ s'', checkJobList V pins J I ds t.2.2 t.2.1 = .ok (.ok (), s'') := by
  have main := pool_prefix H ths hstart hchain hinc ds.size (Nat.le_refl _) hcov
  intro th hth
  obtain ⟨r', hc⟩ := (hchain th hth).toE
  obtain ⟨⟨a', h, -, -⟩, -⟩ := pool_walkE H _ _ _ _ (hstart th hth).1 (hstart th hth).2 hc
    fun x hx => have := hrange th hth x hx; ⟨this, main x (by omega)⟩
  exact ⟨a', h⟩

/-- **A run past every record**: con-leche's accepting run (`CheckRun`) of the denoted records, from
the empty environment to the one they denote, at distinct names. -/
theorem PoolHyps.run (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call)
    (h : RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 ds.size) :
    ConLeche.CheckRun ConAgua.config.toCheckConfig pinsP S dsP ConLeche.Env.empty (ConLeche.streamEnv dsP) ∧
      ((ConLeche.Cached.recsConsts false dsP).map (·.name)).Nodup := by
  obtain ⟨-, hnd, hr⟩ := h
  rw [List.take_of_length_le (by rw [H.hlen]; exact Nat.le_refl _), ConAgua.config_installs] at hnd hr
  exact ⟨hr, hnd⟩

/-! ## The twin's jobs in order -/

/-- **The jobs in order extend the run**: from a worker's state, an accepting list over `t‥t+c-1`
after a run to `t` ends in a worker's state after a run to `t + c`. -/
theorem seq_prefix (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call) :
    ∀ (c t : Nat) (a a' : AState), WorkerOK s₁ a →
      RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 t → t + c ≤ ds.size →
      checkJobList V pins J I ds (List.range' t c) a = .ok (.ok (), a') →
      WorkerOK s₁ a' ∧ RunTo ConAgua.config.toCheckConfig pinsP S dsP 0 (t + c) := by
  intro c
  induction c with
  | zero =>
    intro t a a' hw hP _ hl
    rw [List.range'_zero] at hl
    cases hl
    exact ⟨hw, hP⟩
  | succ c ih =>
    intro t a a' hw hPt hle hl
    have htk : t < ds.size := by omega
    rw [List.range'_succ] at hl
    cases hrj : recordJob V pins J I t ds[t] a with
    | error ce =>
      have e1 : (checkJobList V pins J I ds (t :: List.range' (t + 1) c)) a =
          .ok (.error (ce, t), AState.abandoned) := by
        simp only [checkJobList, runJob, Array.getElem?_eq_getElem htk, hrj]
      rw [show (checkJobList V pins J I ds (t :: List.range' (t + 1) c)) a = _ from hl] at e1
      cases e1
    | ok v =>
      obtain ⟨u, a₁⟩ := v
      cases u
      rw [checkJobList_cons_ok htk hrj] at hl
      obtain ⟨hw₁, hP₁⟩ := H.job hw htk hPt hrj
      have := ih (t + 1) a₁ a' hw₁ hP₁ (by omega) hl
      rwa [show t + 1 + c = t + (c + 1) by omega] at this

/-- **The fold invariant at each job** from a worker's state `a`: after the jobs before it accepted
in order. -/
theorem seq_fold (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call) {a : AState} (hw : WorkerOK s₁ a) :
    ∀ (t : Nat) (a' : AState), t < ds.size →
      checkJobList V pins J I ds (List.range' 0 t) a = .ok (.ok (), a') →
      ∃ env, FoldOK ConAgua.lim env (I.view t) (AM.st enterScratch a') := by
  intro t a' ht hl
  obtain ⟨hw', hP⟩ := seq_prefix H t 0 a a' hw (.zero dsP) (by omega) hl
  rw [Nat.zero_add] at hP
  exact H.foldOK ht hP hw'

/-- **The jobs in order end in a worker's state.** -/
theorem seq_worker (H : PoolHyps (pins := pins) (pinsP := pinsP) (ds := ds) (dsP := dsP) (I := I)
      (s₁ := s₁) (J := J) (S := S) Rel Call) {a a' : AState} (hw : WorkerOK s₁ a)
    (hl : checkJobList V pins J I ds (List.range ds.size) a = .ok (.ok (), a')) : WorkerOK s₁ a' := by
  rw [List.range_eq_range'] at hl
  exact (seq_prefix H ds.size 0 a a' hw (.zero dsP) (by omega) hl).1

end pool

/-! ## The `check_jobs` loop as a worker -/

/-- **A `record_job(k)` call that returns**, at some fuel. -/
def RecCall (p : Prog) (k : Nat) (m m' : Mem) : Prop :=
  ∃ (n : Nat) (r : List Word), n ≤ 2 ^ 62 ∧ callE p n "record_job" [UInt64.ofNat k] m = .ok (r, m')

/-- **A returning `check_jobs` loop is a chain of `record_job` calls** over the jobs `j‥hi - 1`. -/
theorem checkJobsLoop_chain {p : Prog} {hi : Word} :
    ∀ (n : Nat), n ≤ 2 ^ 62 + 1 → ∀ (m : Mem) (j : Word) (q : Mem), checkJobsE.loop1 p n m j hi = .ok q →
      JobChain (RecCall p) m (List.range' j.toNat (hi.toNat - j.toNat)) := by
  intro n
  induction n with
  | zero =>
    intro _ m j q hq
    rw [checkJobsE.loop1.eq_1] at hq; cases hq
  | succ n ih =>
    intro hn m j q hq
    by_cases g : j < hi
    · rw [checkJobsE.loop1.arm1 _ _ _ _ _ g] at hq
      rw [range'_cons_word g]
      cases hc : callE p n "record_job" [j] m with
      | error e => rw [hc, checkJobsE.k_record_job.none] at hq; cases hq
      | ok q1 =>
        obtain ⟨r, m₁⟩ := q1
        rw [hc, checkJobsE.k_record_job.arm1] at hq
        exact .cons ⟨n, r, by omega, by rw [UInt64.ofNat_toNat]; exact hc⟩ (ih (by omega) m₁ (j + 1) q hq)
    · have : hi.toNat - j.toNat = 0 := by have : ¬ j.toNat < hi.toNat := g; omega
      rw [this]
      exact .nil m

/-- **`record_job` calls as the pool's step**, from the job relation (`JobPost` from `a₀`) and the
facts `recordJob_ref` takes, at `a₀`, at the run's solution `J`. -/
theorem recCall_step {pins : List INatOpPinSet} {pinsP : List ConLeche.NatOpPinSet}
    {dn : NIdx → Option ConLeche.Name} {ds : Array IDeclaration} {p : Prog} {J : Option ISolution}
    {I : IStreamIndex}
    (hP : JobProg pins dn ds p) (hFD : FrontDecls ds) (hLD : DeclsLpsDn dn ds) (hdn : DnPers dn)
    (hpp : PersPinSets pins) (hds : ds.size < 2 ^ 64)
    {a₀ : AState} (hden : ∀ x ∈ ds.toList, PersDecl x ∧ ∃ d, Frontend.denoteDecl a₀.store x = some d)
    (hPD : PinsDenote a₀.store pins pinsP) (hrec : JobSpec pins pinsP J a₀)
    (hcrs : CrsFor pins dn ds p J) :
    ∀ (k : Nat) (r r' : Mem) (a : AState) (hk : k < ds.size), JobPost pins dn ds J I a₀ r a →
      RecCall p k r r' → (∃ env, FoldOK ConAgua.lim env (I.view k) (AM.st enterScratch a)) →
      ∃ a', recordJob V pins J I k ds[k] a = .ok ((), a') ∧ JobPost pins dn ds J I a₀ r' a' := by
  intro k r r' a hk ⟨hJ, hx, hp⟩ ⟨n, rs, hn, hc⟩ hF
  have hkw : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hk hds)
  have hden' : ∀ x ∈ ds.toList, PersDecl x ∧ ∃ d, Frontend.denoteDecl a.store x = some d :=
    fun x hx' => by
      obtain ⟨h1, d, h2⟩ := hden x hx'
      exact ⟨h1, d, denoteDecl_pext hx h1 h2⟩
  have hPD' := PinsDenote.pmono hx pins pinsP hpp hPD
  have hk' : (UInt64.ofNat k).toNat < ds.size := by rw [hkw]; exact hk
  have hr := recordJob_ref hP hFD hLD hdn hpp (N := n) hn hk' hJ (hrec.pmono hx) hcrs (by rw [hkw]; exact hF)
    hden' hPD'
  rw [hc] at hr
  obtain ⟨u, a₁, hrun, hJ₁, hx₁, hp₁⟩ := hr
  refine ⟨a₁, ?_, hJ₁, hx.trans hx₁, hp₁.trans hp⟩
  have e : recordJob V pins J I (UInt64.ofNat k).toNat ds[(UInt64.ofNat k).toNat] = recordJob V pins J I k ds[k] := by
    simp only [hkw]
  rw [← e]; cases u; exact hrun

end L.Arena
