module

public import ConAgua.Checker.CompareTwinC
public import ConAgua.Arena.PoolJobs
import ConRon.Bridge.Compare.Stages
import ConRon.Bridge.Compare.Side
import ConRon.Bridge.Checker.Index
import ConRon.Bridge.Checker.Pool
import ConRon.Bridge.Checker.Pooled
import ConRon.Bridge.Inductives.Decl
import ConRon.Bridge.Specs
public import ConAgua.Final.CompareTwin
import ConRon.Bridge.Checker.Install

@[expose] public section

/-!
# The twin's side of both phases' jobs at the challenge's index state (lane compare2, design (i))

Both check phases start from `sI`, the state after the challenge's index build.

* `poolHypsS_I`: the facts `pool_twin` takes (`PoolHyps`) for the solution's records `dsS`, its
  index `IS`, at `sI`: the solution's index build's facts carried to `sI` by `Ext`/`PExt`
  monotonicity (as `twinComparesAcceptsPooled_pure`).
* `poolHypsJ_ofPI`: the same for the challenge's records with the solution, from the solution's pool
  at `sI` (`PoolJobs`): the solution's records' distinct names by the pool's induction (`pool_prefix`)
  over the twin's own jobs.
-/

namespace L.Checker

open L L.Arena ConAgua.Final
open ConLeche ConRon.Arena ConRon.Arena.Frontend
open ConRon.Bridge ConRon.Bridge.Frontend

local notation "VM" => ConLeche.CheckMode.verified

/-- **The solution's pool facts at the challenge's index state**: after the challenge's index
build (`sI`), the solution's records and pins denote, its index denotes, for any worker step. -/
theorem poolHypsS_I {bC bS : ByteArray} (PC : PhaseC bC bS)
    {IC : IStreamIndex} {sI : AState} (hidx : buildIndex PC.recsC.toArray PC.sG = .ok (.ok IC, sI))
    {σ : Type} (Rel : σ → AState → Prop) (Call : Nat → σ → σ → Prop) :
    ∃ (pinsP : List ConLeche.NatOpPinSet) (dsP : List ConLeche.Declaration),
      StateOK sI ∧ JobSpec PC.ipins pinsP none sI ∧ PersPinSets PC.ipins ∧
      (∀ x ∈ PC.dsS.toList, PersDecl x ∧ ∃ d, Frontend.denoteDecl sI.store x = some d) ∧
      PinsDenote sI.store PC.ipins pinsP ∧
      IndexDenotes sI.store PC.IS (ConLeche.Cached.buildIndex false dsP.toArray) ∧ PersIFBase PC.IS.base ∧
      sI.store.scratchOn = false ∧
      ((∀ (k : Nat) (r r' : σ) (a : AState) (hk : k < PC.dsS.size), Rel r a → Call k r r' →
        (∃ env, FoldOK ConAgua.lim env (PC.IS.view k) (AM.st enterScratch a)) →
        ∃ a', recordJob VM PC.ipins none PC.IS k PC.dsS[k] a = .ok ((), a') ∧ Rel r' a') →
      PoolHyps (pins := PC.ipins) (pinsP := pinsP) (ds := PC.dsS) (dsP := dsP) (I := PC.IS)
        (s₁ := sI) (J := none) (S := none) Rel Call) := by
  -- the solution
  have ho := StagesOut.cmp PC.pfx PC.pinsR
  obtain ⟨dsSP, hdenS⟩ := ho.den
  obtain ⟨-, hxF, -, -, hIS, hpIS⟩ :=
    buildIndex_run constsSpec tablesSpec ho.drv ho.pp ho.off ho.pd hdenS PC.idx
  rw [ho.al] at hIS
  -- the challenge
  obtain ⟨-, hxFG, -, -, hoC⟩ := PC.out
  obtain ⟨_, hdenC⟩ := hoC.den
  obtain ⟨hstI, hxGI, hpI', hoffI, -, -⟩ :=
    buildIndex_run constsSpec tablesSpec hoC.drv hoC.pp hoC.off hoC.pd hdenC hidx
  have hxEI : Ext PC.sE.store sI.store := hxF.trans (hxFG.trans hxGI)
  have hIS' := hIS.pmono hpIS (PExt.of_ext (hxFG.trans hxGI))
  obtain ⟨hlen, hget⟩ := denoteDecls_getElem hdenS
  have hden' : ∀ (i : Nat) (hi : i < PC.dsS.size), ∃ hi' : i < dsSP.length,
      Frontend.denoteDecl sI.store PC.dsS[i] = some dsSP[i] := fun i hi => by
    obtain ⟨hi', h⟩ := hget i (by simpa using hi)
    exact ⟨hi', Frontend.denoteDecl_ext hxEI (by simpa using h)⟩
  have hrec : RecordSpec ConAgua.config.toCheckConfig PC.ipins PC.pins none none :=
    recordSpec rfl CoreSpec.of_core ConRon.Bridge.Inductives.indSpec_of_bridge
  have hPD := PinsDenote.mono hxGI PC.ipins PC.pins hoC.pinsDn
  refine ⟨PC.pins, dsSP, hstI.state, .none hrec, ho.pps, fun x hx => ⟨ho.pd x hx, ?_⟩, hPD, hIS', hpIS,
    hoffI, fun hstep =>
    { hrec := hrec, hpp := ho.pps, hlim := by rw [hpI']; exact hoC.lim, hsol := trivial,
      hpinsOK := hoC.drv.pins.pmono hoC.pp (PExt.of_ext hxGI) hpI',
      hpersPins := hoC.pp.mono hpI', hal := by rw [hpI']; exact hoC.al, hpins := hPD, hpd := ho.pd, hlen := by simpa using hlen,
      hden := hden', hI := hIS', hpI := hpIS, hstep := hstep }⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨_, hd⟩ := hden' i (by simpa using hi)
  exact ⟨_, by simpa using hd⟩

/-- **The challenge's pool facts, from the solution's pool at the challenge's index state**. -/
theorem poolHypsJ_ofPI {bC bS : ByteArray} (PC : PhaseC bC bS)
    {IC : IStreamIndex} {sI : AState} (hidx : buildIndex PC.recsC.toArray PC.sG = .ok (.ok IC, sI))
    (hPS : PoolJobs VM PC.ipins none PC.IS PC.dsS sI)
    {σ : Type} (Rel : σ → AState → Prop) (Call : Nat → σ → σ → Prop) :
    ∃ (pinsP : List ConLeche.NatOpPinSet) (dsP : List ConLeche.Declaration)
      (S : ConLeche.Solution),
      StateOK sI ∧ JobSpec PC.ipins pinsP (some (solutionOf PC.IS PC.recsC)) sI ∧
      PersPinSets PC.ipins ∧
      (∀ x ∈ PC.recsC.toArray.toList, PersDecl x ∧ ∃ d, Frontend.denoteDecl sI.store x = some d) ∧
      PinsDenote sI.store PC.ipins pinsP ∧
      ((∀ (k : Nat) (r r' : σ) (a : AState) (hk : k < PC.recsC.toArray.size), Rel r a → Call k r r' →
        (∃ env, FoldOK ConAgua.lim env (IC.view k) (AM.st enterScratch a)) →
        ∃ a', recordJob VM PC.ipins (some (solutionOf PC.IS PC.recsC)) IC k PC.recsC.toArray[k] a =
          .ok ((), a') ∧ Rel r' a') →
      PoolHyps (pins := PC.ipins) (pinsP := pinsP) (ds := PC.recsC.toArray) (dsP := dsP) (I := IC)
        (s₁ := sI) (J := some (solutionOf PC.IS PC.recsC)) (S := some S) Rel Call) := by
  -- the solution's records' distinct names, from its pool at `sI`
  obtain ⟨_, dsSP, hstS, -, -, -, -, hIS', hpIS, -, hHS⟩ := poolHypsS_I PC hidx (fun r a : AState => r = a)
    (RecordRun PC.ipins none PC.IS PC.dsS)
  have HS := hHS fun k r r' a hk e ⟨_, hj⟩ _ => ⟨r', e ▸ hj, rfl⟩
  obtain ⟨partsS, hcovS, -, hincS, haccS⟩ := hPS
  have hndS := (HS.run (pool_prefix HS (partsS.map fun w => (sI.worker, sI.worker, w))
    (fun t ht => by obtain ⟨w, -, rfl⟩ := List.mem_map.mp ht; exact ⟨rfl, WorkerOK.start hstS⟩)
    (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
      obtain ⟨_, h⟩ := haccS w hw
      exact checkJobList_chain w _ _ h)
    (fun t ht => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht; exact hincS w hw) PC.dsS.size
    (Nat.le_refl _) (fun k hk => by
      obtain ⟨w, hw, hkw⟩ := hcovS k hk
      exact ⟨_, List.mem_map_of_mem hw, hkw⟩) _ (Nat.le_refl _))).2
  -- the challenge
  obtain ⟨-, -, -, -, hoC⟩ := PC.out
  obtain ⟨dsP, hdenC⟩ := hoC.den
  obtain ⟨hstI, hxGI, hpI', -, hI, hpI⟩ :=
    buildIndex_run constsSpec tablesSpec hoC.drv hoC.pp hoC.off hoC.pd hdenC hidx
  rw [hoC.al] at hI
  have hmates := (solutionOf_mates (I := PC.IS) hoC.drv.state.wf (ConLeche.streamEnv dsSP) hdenC
    (fun x hx => hoC.pd x hx)).mono hxGI
  have hsol : SolRel sI.store (some (solutionOf PC.IS PC.recsC))
      (some ⟨ConLeche.streamEnv dsSP, dsP⟩) := ⟨⟨false, dsSP, rfl, hIS', hpIS, hndS⟩, hmates⟩
  have hcvm : CvMatesDen sI.store (solutionOf PC.IS PC.recsC).mates :=
    (cvMatesDen_solutionOf hdenC (fun x hx => hoC.pd x hx)).ext hxGI
  obtain ⟨hlen, hget⟩ := denoteDecls_getElem hdenC
  have hden' : ∀ (i : Nat) (hi : i < PC.recsC.toArray.size), ∃ hi' : i < dsP.length,
      Frontend.denoteDecl sI.store PC.recsC.toArray[i] = some dsP[i] := fun i hi => by
    obtain ⟨hi', h⟩ := hget i (by simpa using hi)
    exact ⟨hi', Frontend.denoteDecl_ext hxGI (by simpa using h)⟩
  have hrec : RecordSpec ConAgua.config.toCheckConfig PC.ipins PC.pins
      (some (solutionOf PC.IS PC.recsC)) (some ⟨ConLeche.streamEnv dsSP, dsP⟩) :=
    recordSpec rfl CoreSpec.of_core ConRon.Bridge.Inductives.indSpec_of_bridge
  have hPD := PinsDenote.mono hxGI PC.ipins PC.pins hoC.pinsDn
  refine ⟨PC.pins, dsP, _, hstI.state,
    ⟨_, hrec, fun s hs hx => ⟨hsol.at hs hx, fun J' hJ' => by cases hJ'; exact hcvm.pmono hx⟩⟩,
    hoC.pps, fun x hx => ⟨hoC.pd x hx, ?_⟩, hPD, fun hstep =>
    { hrec := hrec, hpp := hoC.pps, hpinsOK := hoC.drv.pins.pmono hoC.pp (PExt.of_ext hxGI) hpI',
      hpersPins := hoC.pp.mono hpI', hlim := by rw [hpI']; exact hoC.lim,
      hal := by rw [hpI']; exact hoC.al, hpins := hPD, hsol := hsol, hpd := hoC.pd,
      hlen := by simpa using hlen, hden := hden', hI := hI, hpI := hpI, hstep := hstep }⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨_, hd⟩ := hden' i (by simpa using hi)
  exact ⟨_, by simpa using hd⟩

end L.Checker
