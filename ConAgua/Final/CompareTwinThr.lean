module

public import ConAgua.Final.CompareTwin
import ConAgua.Arena.PoolJobs
import ConLeche.Model.Solution
import ConLeche.Verify.Cached.DeclsComplete
import ConLeche.Verify.CheckDecls
import ConLeche.Model.IsModelJson
import ConRon.Bridge.Specs
import ConRon.Bridge.Inductives.Decl
import ConLeche.Verify.Driver.Copies
import ConLeche.Verify.Cached.PureRun
import ConRon.Bridge.Checker.Install
import ConRon.Bridge.Checker.Index
import ConRon.Bridge.Checker.Pool
import ConRon.Bridge.Checker.Pooled
import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.Frontend.FileFalse
import ConLeche.Verify.Frontend.Prepare


@[expose] public section

/-!
# The threaded compared run's twin: each worker's challenge jobs from its solution jobs (lane compare2)

`TwinComparesAcceptsPooled` (`Final/CompareTwin.lean`): after the stages up to the challenge's index
build (`sI`), workers each run some of the solution's jobs from `sI.worker` and then, continuing,
some of the challenge's with the solution (`PoolJobs2`).

* `twinComparesAcceptsPooled_pure`: con-leche's specification accepts the solution and the challenge
  with it (con-ron's `stagesC_accept`): the solution's jobs by the pool's induction over the workers'
  solution lists (`pool_prefix`), each of which ends in a worker's state of `sI` (`pool_walkE`), and
  the challenge's over the workers' challenge lists, each from the state its solution list ended in.
* `twinComparesAcceptsPooled_model`, `_no_False`: the challenge has a model; no `False` in it.
  The sequential ones (`Final/CompareTwinSeq.lean`) follow by `TwinComparesAccepts.pooled`.
-/

namespace ConAgua.Final

open ConLeche ConRon.Arena ConRon.Arena.Frontend
open ConRon.Bridge ConRon.Bridge.Frontend L.Arena

universe w

/-- con-ron: proof/ConRon/Bridge/Compare/Stages.lean stagesC_accept, with each worker's solution
jobs from the challenge's index state and its challenge jobs from the state they end in — **what the
threaded comparison's accept means, in con-leche's terms**: con-leche's parser reads both files, and
con-leche's specification accepts the solution (`checkDeclsPure`), and the challenge with the
solution (`checkChallengePure`), each prepared with some prelude, at `ConAgua.config` and the twin's
pin list. -/
theorem twinComparesAcceptsPooled_pure {bC bS : ByteArray} (h : TwinComparesAcceptsPooled bC bS) :
    ∃ (pins : List NatOpPinSet) (preC : ConLeche.Frontend.PreludeIx)
      (rcC rcS : ConLeche.Frontend.ParseResultD),
      ConLeche.Frontend.parseChunks [bC] = .ok rcC ∧ ConLeche.Frontend.parseChunks [bS] = .ok rcS ∧
      checkDeclsPure config.toCheckConfig pins
          (ConLeche.Frontend.preparePrelude preC rcS.decls).toList =
        .ok (ConLeche.streamEnv (ConLeche.Frontend.preparePrelude preC rcS.decls).toList) ∧
      checkChallengePure config.toCheckConfig pins
          (ConLeche.Frontend.preparePrelude preC rcS.decls).toList
          (ConLeche.Frontend.preparePrelude preC rcC.decls).toList =
        .ok (ConLeche.streamEnv ((ConLeche.Frontend.preparePrelude preC
          rcC.decls).toList.map ConLeche.sideRecord)) := by
  have hk : CoreSpec ConRon.Arena.checkFuel := CoreSpec.of_core
  have hind : IndSpec := ConRon.Bridge.Inductives.indSpec_of_bridge
  obtain ⟨pins, ipins, dsS, recsC, IS, IC, sI, hSt, parts, hcovS, hcovC, hrng, hinc, hacc⟩ := h
  obtain ⟨sA, sB, sC, sC', sD, sE, sF, sG, sH, pre, rC, rS, dsC, hA, hB, hC, hCS, hDS, hE, hidxS,
    hDC, -, hside, hidxC⟩ := hSt
  obtain ⟨hoff, hst, hpp, hal, hlim, hipins, hpps, hpd, hpersPre, hpersRC, rcC, rcS, preC, hclC, hclS,
    hrelPre, hrelC, hdenS, -⟩ := stagesC_frame hA hB hC hCS hDS hE
  -- no axiom but the known ones is installed (`config`)
  replace hal : sE.pins.allowAxioms = false := hal
  obtain ⟨hstF, hxF, hpF, hoffF, hIS, hpIS⟩ :=
    buildIndex_run constsSpec tablesSpec hst hpp hoff hpd hdenS hidxS
  rw [hal] at hIS
  -- the challenge's preparation and its records
  obtain ⟨hstepG, hpersC, hclPrepC⟩ :=
    preparePrelude_run (preC := preC) hstF.state hoffF (hstF.pins)
      (denoteDeclArray_ext hxF hrelPre) hpersPre (denoteDeclArray_ext hxF hrelC) hpersRC hDC
  have hdenC : denoteDecls sG.store dsC.toList =
      some (ConLeche.Frontend.preparePrelude preC rcC.decls).toList :=
    denoteDeclArray_iff.mp hclPrepC
  obtain ⟨rfl, hdenR, hpersR⟩ := sideRecordsGo_run hstepG.ok (hstF.pins.mono hstepG.ext hstepG.pins)
    dsC.toList [] recsC _ [] rfl hdenC hside
  simp only [List.nil_append] at hdenR
  have hpR : ∀ x ∈ recsC, PersDecl x :=
    hpersR (fun _ h => nomatch h) (fun x hx => hpersC x (by simpa using hx))
  have hstG : DriverOK sG := DriverOK.of_check
    (hstF.monoF hstepG.ok hstepG.ext hstepG.cframe hstepG.pins) hstepG.pins
  have hxEG : Ext sE.store sG.store := hxF.trans hstepG.ext
  have hoffG : sG.store.scratchOn = false := by rw [hstepG.scratch]; exact hoffF
  have hppG : PersPins sG := hpp.mono (by rw [hstepG.pins, hpF])
  have halG : sG.pins.allowAxioms = false := by rw [hstepG.pins, hpF]; exact hal
  -- the challenge's index: the state both phases' jobs start from
  obtain ⟨hstI, hxI, hpI, -, hICd, hpIC⟩ :=
    buildIndex_run constsSpec tablesSpec hstG hppG hoffG (by simpa using hpR) (by simpa using hdenR)
      hidxC
  rw [halG] at hICd
  have halI : sI.pins.allowAxioms = false := by rw [hpI]; exact halG
  have hxEI : Ext sE.store sI.store := hxEG.trans hxI
  have hpinsOK : PinsOK sI := hstI.pins
  have hppI : PersPins sI := hppG.mono hpI
  have hPD : PinsDenote sI.store ipins pins := PinsDenote.mono hxEI ipins pins hipins
  have hlimI : sI.pins.maxNatSize = ConAgua.lim := by
    rw [hpI, hstepG.pins, hpF]; exact hlim
  let dsPS := (ConLeche.Frontend.preparePrelude preC rcS.decls).toList
  let dsPC := (ConLeche.Frontend.preparePrelude preC rcC.decls).toList.map ConLeche.sideRecord
  -- the solution's jobs (`PoolHyps` over the twin's own runs): a run past every record
  obtain ⟨hlen, hget⟩ := denoteDecls_getElem hdenS
  have HS : PoolHyps (pins := ipins) (pinsP := pins) (ds := dsS) (dsP := dsPS) (I := IS) (s₁ := sI)
      (J := none) (S := none) (fun r a : AState => r = a) (RecordRun ipins none IS dsS) :=
    { hrec := recordSpec rfl hk hind, hpp := hpps, hpinsOK := hpinsOK, hpersPins := hppI,
      hlim := hlimI, hal := halI, hpins := hPD, hsol := trivial, hpd := hpd
      hlen := by simpa [dsPS] using hlen
      hden := fun i hi => by
        obtain ⟨hi', h⟩ := hget i (by simpa using hi)
        exact ⟨hi', Frontend.denoteDecl_ext hxEI (by simpa [dsPS] using h)⟩
      hI := hIS.pmono hpIS (PExt.of_ext (hstepG.ext.trans hxI)), hpI := hpIS
      hstep := fun k r r' a hk e ⟨_, hj⟩ _ => ⟨r', e ▸ hj, rfl⟩ }
  have hpreS := pool_prefix HS (parts.map fun q => (sI.worker, sI.worker, q.1))
    (fun t ht => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp ht; exact ⟨rfl, WorkerOK.start hstI.state⟩)
    (fun t ht => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      obtain ⟨_, -, h1, -⟩ := hacc q hq
      exact checkJobList_chain _ _ _ h1)
    (fun t ht => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht; exact (hinc q hq).1) dsS.size
    (Nat.le_refl _) (fun k hk => by
      obtain ⟨q, hq, hkq⟩ := hcovS k hk
      exact ⟨_, List.mem_map_of_mem hq, hkq⟩)
  obtain ⟨hrunS, hndS⟩ := HS.run (hpreS _ (Nat.le_refl _))
  -- each worker's solution list ends in a worker's state of `sI`
  have hend : ∀ q ∈ parts, ∀ w, checkJobList .verified ipins none IS dsS q.1 sI.worker = .ok (.ok (), w) →
      WorkerOK sI w := fun q hq w h => by
    obtain ⟨r', hc⟩ := (checkJobList_chain _ _ _ h).toE
    obtain ⟨⟨a', h', -, hw⟩, -⟩ := pool_walkE HS q.1 _ r' sI.worker rfl (WorkerOK.start hstI.state) hc
      fun x hx => have := (hrng q hq).1 x hx; ⟨this, hpreS x (Nat.le_of_lt this)⟩
    rw [h] at h'
    cases h'
    exact hw
  -- the challenge's jobs, with the solution, each worker from where its solution jobs ended
  obtain ⟨hlenC, hgetC⟩ := denoteDecls_getElem hdenR
  have HC : PoolHyps (pins := ipins) (pinsP := pins) (ds := recsC.toArray) (dsP := dsPC) (I := IC)
      (s₁ := sI) (J := some (solutionOf IS recsC)) (S := some ⟨ConLeche.streamEnv dsPS, dsPC⟩)
      (fun r a : AState => r = a) (RecordRun ipins (some (solutionOf IS recsC)) IC recsC.toArray) :=
    { hrec := recordSpec rfl hk hind, hpp := hpps, hpinsOK := hpinsOK, hpersPins := hppI,
      hlim := hlimI, hal := halI, hpins := hPD
      hsol := ⟨⟨false, dsPS, rfl, HS.hI, hpIS, hndS⟩, (solutionOf_mates hstepG.ok.wf _ hdenR hpR).mono hxI⟩
      hpd := by simpa using hpR, hlen := by simpa [dsPC] using hlenC
      hden := fun i hi => by
        obtain ⟨hi', h⟩ := hgetC i (by simpa using hi)
        exact ⟨hi', Frontend.denoteDecl_ext hxI (by simpa [dsPC] using h)⟩
      hI := hICd, hpI := hpIC, hstep := fun k r r' a hk e ⟨_, hj⟩ _ => ⟨r', e ▸ hj, rfl⟩ }
  have hrunC := (HC.run (pooled_foldP (Inv := WorkerOK sI)
    (Run := RecordRun ipins (some (solutionOf IS recsC)) IC recsC.toArray) (N := recsC.toArray.size)
    (P := RunTo config.toCheckConfig pins (some ⟨ConLeche.streamEnv dsPS, dsPC⟩) dsPC 0) (.zero dsPC)
    (fun hkN hw hP ⟨_, hj⟩ => HC.job hw hkN hP hj) (fun ⟨hk, _⟩ => hk) (parts.map (·.2))
    (fun t ht => by obtain ⟨q, hq, ht'⟩ := hcovC t ht; exact ⟨q.2, List.mem_map_of_mem hq, ht'⟩)
    (fun w hw => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw; exact (hinc q hq).2)
    (fun w hw => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
      obtain ⟨w₁, w₂, h1, h2⟩ := hacc q hq
      exact ⟨w₁, hend q hq w₁ h1, checkJobList_chain _ _ _ h2⟩))).1
  exact ⟨pins, preC, rcC, rcS, hclC, hclS,
    checkDeclsPureWith_ok.mpr ⟨hrunS, fun h => nomatch (h : false = true)⟩,
    checkDeclsPureWith_ok.mpr ⟨hrunC, fun h => nomatch (h : false = true)⟩⟩

/-- con-ron: proof/ConRon/MainTheorem/PureStored.lean stagesC_isModel — **the challenge of a
comparison the twin accepts as the threads run it has a model**: con-leche's specification accepts
the solution and the challenge with it, and the challenge's records have a model in every set theory
(`IsModel`, the statement of con-leche's `main_compare_json_model`; its `solution_model_exists`).
Nothing is concluded about a model of the solution. -/
theorem twinComparesAcceptsPooled_model (V : Type w) [SetTheory V] {bC bS : ByteArray}
    (h : TwinComparesAcceptsPooled bC bS) :
    ∃ (pins : List NatOpPinSet) (preC : ConLeche.Frontend.PreludeIx)
      (rcC rcS : ConLeche.Frontend.ParseResultD) (envS envC : Env),
      ConLeche.Frontend.parseChunks [bC] = .ok rcC ∧ ConLeche.Frontend.parseChunks [bS] = .ok rcS ∧
      checkDeclsPure config.toCheckConfig pins
        (ConLeche.Frontend.preparePrelude preC rcS.decls).toList = .ok envS ∧
      checkChallengePure config.toCheckConfig pins
        (ConLeche.Frontend.preparePrelude preC rcS.decls).toList
        (ConLeche.Frontend.preparePrelude preC rcC.decls).toList = .ok envC ∧
      ∃ model, IsModel V model (· ∈ constantsOf rcC.decls.toList) := by
  obtain ⟨pins, preC, rcC, rcS, hC, hS, h1, h2⟩ := twinComparesAcceptsPooled_pure h
  obtain ⟨model, hI⟩ := solution_model_exists V config rfl rfl pins
    (ConLeche.Frontend.preparePrelude preC rcS.decls) (ConLeche.Frontend.preparePrelude preC rcC.decls)
    (by rw [(ConLeche.Cached.checkDecls_iff (cfg := config) rfl).mpr h1]; rfl)
    (by rw [(ConLeche.Cached.checkChallenge_iff (cfg := config) rfl).mpr h2]; rfl)
  exact ⟨pins, preC, rcC, rcS, _, _, hC, hS, h1, h2, model, hI.anti fun _ => constantsOf_preparePrelude⟩

/-- **No `False` in the challenge of a comparison the twin accepts as the threads run it**: a
challenge file that declares a theorem of type `False` is not accepted, whatever the solution. The
theorem's record installs a constant of type `False` (the theorem, or the axiom of its statement,
`sideRecord`), and the challenge's environment has a model (`solution_envModel`). -/
theorem twinComparesAcceptsPooled_no_False (V : Type w) [SetTheory V] {bC bS : ByteArray}
    (hfalse : jsonWithTheoremFalse [bC]) (h : TwinComparesAcceptsPooled bC bS) : False := by
  obtain ⟨pins, preC, rcC, rcS, hclC, -, h1, h2⟩ := twinComparesAcceptsPooled_pure h
  obtain ⟨mp⟩ := ConLeche.Model.Solution.solution_envModel (V := V) (cfg := config) rfl rfl
    ((ConLeche.Cached.checkDecls_iff (cfg := config) rfl).mpr h1)
    ((ConLeche.Cached.checkDeclsWith_iff (cfg := config) rfl).mpr h2)
  have hnd := (checkDeclsPureWith_ok.mp h2).1.nodup rfl
  obtain ⟨cv, vl, hty, hmem⟩ := ConLeche.Frontend.parseChunks_jsonWithTheoremFalse hfalse hclC
  have hmem' : Declaration.thmDecl cv vl ∈
      (ConLeche.Frontend.preparePrelude preC rcC.decls).toList := by
    simpa using ConLeche.Frontend.mem_preparePrelude (pre := preC) hmem
  have hc : ∃ c ∈ ConLeche.declConstants (ConLeche.sideRecord (.thmDecl cv vl)),
      c.toConstantVal.type = .const falseName [] := by
    simp only [ConLeche.sideRecord]
    split
    · next hb =>
      have hbi : ConLeche.builtinAxiomName cv.name = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb; exact hb.1
      have hq : cv.name ≠ quotSoundName := fun h => by
        simp [ConLeche.builtinAxiomName, h] at hbi
      have hs : cv.name ≠ sorryAxName := fun h => by
        simp [ConLeche.builtinAxiomName, h] at hbi
      exact ⟨.axiomInfo cv, by simp [ConLeche.declConstants, hq, hs], hty⟩
    · exact ⟨.thmInfo cv, by simp [ConLeche.declConstants], hty⟩
  obtain ⟨c, hcd, hcty⟩ := hc
  have hcs : c ∈ (ConLeche.streamEnv ((ConLeche.Frontend.preparePrelude preC
      rcC.decls).toList.map ConLeche.sideRecord)).consts :=
    (ConLeche.Driver.mem_streamEnv_consts _ _).2
      (.inl ⟨_, List.mem_map_of_mem hmem', hcd⟩)
  exact ConLeche.Model.no_constant_of_False mp (ConLeche.Driver.find?_of_nodup hnd hcs) hcty

/-- info: 'ConAgua.Final.twinComparesAcceptsPooled_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twinComparesAcceptsPooled_model

/-- info: 'ConAgua.Final.twinComparesAcceptsPooled_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twinComparesAcceptsPooled_no_False

end ConAgua.Final
