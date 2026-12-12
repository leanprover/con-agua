module

public import ConAgua.Arena.ErToIwBlk
public import ConAgua.Arena.DeclRomStubs
public import ConRon.Arena.Frontend.Readback
import ConAgua.Arena.IndDecStab
import ConAgua.Arena.DeclAndPinIndDec
import ConAgua.Arena.IndPartsSpec.RulePrefixAt

@[expose] public section

/-!
# A decoded block slice and its denotation's length (lane `decls4`)

`decRBlk_dec`: a nonempty block slice (`decRBlk`, a ROM reader's answer) decodes in the memory
itself, below the pool's top; `denoteCIList_length`: a denoted constant list is as long as the
handle list. Used by the pinned basis blocks' entry points (`DeclBasisRef.lean`, `QuotAtT.lean`).
-/

namespace L.Arena

open ConRon.Arena
open L.Ind (iwTop decRBlk decPL iwN truncM erA truncM_iw_get)

theorem denoteCIList_length {st : ConRon.Arena.EStore} :
    ∀ (cis : List IConstantInfo) (cs : List ConLeche.ConstantInfo),
      ConRon.Arena.Frontend.denoteCIList st cis = some cs → cis.length = cs.length
  | [], cs, h => by simp [ConRon.Arena.Frontend.denoteCIList] at h; subst h; rfl
  | c :: cis, cs, h => by
    simp only [ConRon.Arena.Frontend.denoteCIList] at h
    split at h
    · rename_i x xs _ hxs
      simp only [Option.some.injEq] at h; subst h
      simp [denoteCIList_length cis xs hxs]
    · cases h

/-- A decoded block slice of a nonempty block: its pointers decode in the memory itself, below the
pool's top. -/
theorem decRBlk_dec {dn : NIdx → Option ConLeche.Name} {m : Mem} {r : List Word}
    {cis : List IConstantInfo} (h : decRBlk dn m r cis) (hl : cis.length ≠ 0) :
    decPL m (fun q => decCI (erecP m) q) (r.headD 0).toNat (r.tail.headD 0).toNat = some cis ∧
      (r.headD 0).toNat + (r.tail.headD 0).toNat ≤ iwTop m := by
  obtain ⟨hD, -⟩ := h
  have hD' : decPL (truncM m) (fun q => decCI (erA (truncM m)) q) (r.headD 0).toNat
      (r.tail.headD 0).toNat = some cis := hD
  have hlen := L.Ind.decPL_length (truncM m) hD'
  refine ⟨L.Arena.mapM_imp _ _ hD' fun j _ y hy => ?_, ?_⟩
  · simp only [bind, Option.bind_eq_some_iff] at hy ⊢
    obtain ⟨v, hv, hy⟩ := hy
    exact ⟨v, (L.Ind.IWGrow.refl m).truncExt.1.nat? hv, ArrExt.decCI (truncM_erecP m) hy⟩
  · obtain ⟨v, y, hv, -, -⟩ := L.Ind.decPL_get _ _ _ hD' ((r.tail.headD 0).toNat - 1) (by omega)
    simp only [iwN, nat?, Option.map_eq_some_iff] at hv
    obtain ⟨w, hw, -⟩ := hv
    have := (truncM_iw_get hw).1
    omega

end L.Arena
