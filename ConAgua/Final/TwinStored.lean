module

public import ConLeche.Verify.IsModelRecords
public import ConLeche.Verify.Cached.PureRun
public import ConRon.Bridge.Compare.Model
import ConLeche.Verify.Driver.Copies
import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.Inductives.IotaRead
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.CheckerF

public section

/-!
# What the pure and the mixed run store (con-ron's `MainTheorem/PureStored.lean`, restated)

con-leche's main theorems state a model as `IsModel` (`ConLeche/IsModel.lean`): a model of the
input's constants, reached from a model of the environment the checker built
(`isModel_of_envModelS'`) and the fact that this environment stores every record the input
read (`RecordsStored`). con-ron proves the storing half for the runs its Theorem 1 ends at, the
pure fold (`PureRun`) and a comparison's mixed run (`Compare.MixedRun`), in
`ConRon/MainTheorem/PureStored.lean`; that file is not a `module` (con-ron's `MainTheorem` tier
is classic), so no module of ours can import it. These are its two lemmas, with upstream's proofs.
-/

namespace ConAgua.Final

open ConLeche ConLeche.Cached ConRon.Bridge

/-- con-ron: proof/ConRon/MainTheorem/PureStored.lean pureRun_recordsStored — **a pure run from
the empty environment stores its records** (`RecordsStored`). -/
theorem pureRun_recordsStored {pins : List NatOpPinSet} {ds : List Declaration} {E' : Env}
    (h : PureRun pins ds Env.empty E') : RecordsStored (· ∈ constantsOf ds) E' := by
  have henv : E' = streamEnv ds := h.env
  have hnd : NodupNames E' := by
    have := (h.chain (PushChain.refl Env.empty)).2.2.1 List.nodup_nil
    rwa [mkFEnv_env] at this
  have hb := h.blockRead
  have hr := h.reads
  intro c hc
  obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hc
  obtain ⟨ci, hci, hst⟩ := records_stored (hb d hd) c hc
  have hmem : ci ∈ E'.consts := by
    rw [henv]
    exact (Driver.mem_streamEnv_consts ds _).2 (.inl ⟨d, hd, hci⟩)
  have hn : c.name = ci.name := by
    show c.toConstantVal.name = ci.toConstantVal.name
    rw [hst.1]
  exact ⟨ci, hn ▸ Driver.find?_of_nodup hnd hmem, hst, fun _ _ _ _ _ _ => hr d hd ci hci⟩

/-- con-ron: proof/ConRon/MainTheorem/PureStored.lean mixedRun_facts — **a mixed run's records
read their blocks, and its recursors read at its end**: the pure arm a one-step pure run, the
justified arm one axiom (`justifiable_constants`). -/
theorem mixedRun_facts {pinsP : List NatOpPinSet} {JS : Solution} {ds : List Declaration}
    {E E' : Env} (h : Compare.MixedRun pinsP JS ds E E') :
    ∀ d ∈ ds, (∀ block nP, d = .indDecl block nP → BlockRead nP block) ∧
      ∀ ci ∈ declConstants d, RecReads E'.find? ci ∨ ∃ k cv, ci = ConLeche.quotAt k cv := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | @cons pd ds E E₁ E' hs rest ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · have hq : PushChain E₁ (mkFEnv E') := rest.chain (PushChain.refl E₁)
      rcases hs with ⟨-, hF⟩ | ⟨cv, hj, rfl, -, -, -⟩
      · have hp1 : PureRun pinsP [d] E E₁ := .cons hF (.nil _)
        refine ⟨hp1.blockRead d List.mem_cons_self, fun ci hci => ?_⟩
        rcases hp1.reads d List.mem_cons_self ci hci with hR | hR
        · exact .inl (RecReads.mono (fun n c h => ConLeche.PushChain.find?_some hq h) hR)
        · exact .inr hR
      · refine ⟨fun block nP he => ?_, fun ci hci => ?_⟩
        · subst he; simp [Cached.justifiable] at hj
        · rw [(justifiable_constants hj).1, List.mem_singleton] at hci
          subst hci
          exact .inl fun _ _ _ _ _ hcr => nomatch hcr
    · exact ih d hd

/-- con-ron: proof/ConRon/MainTheorem/PureStored.lean mixedRun_recordsStored — **a mixed run
from the empty environment to its stream's environment stores its records**. -/
theorem mixedRun_recordsStored {pinsP : List NatOpPinSet} {JS : Solution}
    {ds : List Declaration} {E' : Env} (h : Compare.MixedRun pinsP JS ds Env.empty E')
    (henv : E' = streamEnv ds) : RecordsStored (· ∈ constantsOf ds) E' := by
  have hnd : NodupNames E' := by
    have := (h.chain (PushChain.refl Env.empty)).2.2.1 List.nodup_nil
    rwa [mkFEnv_env] at this
  have hf := mixedRun_facts h
  intro c hc
  obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hc
  obtain ⟨ci, hci, hst⟩ := records_stored (hf d hd).1 c hc
  have hmem : ci ∈ E'.consts := by
    rw [henv]
    exact (Driver.mem_streamEnv_consts ds _).2 (.inl ⟨d, hd, hci⟩)
  have hn : c.name = ci.name := by
    show c.toConstantVal.name = ci.toConstantVal.name
    rw [hst.1]
  exact ⟨ci, hn ▸ Driver.find?_of_nodup hnd hmem, hst, fun _ _ _ _ _ _ => (hf d hd).2 ci hci⟩

end ConAgua.Final
