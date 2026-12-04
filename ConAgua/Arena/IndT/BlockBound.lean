module

public import ConAgua.Arena.IndT.BlockC
public import ConAgua.Arena.IndT.TailRef
public import ConAgua.Arena.IndPartsSpec.FlagsAt
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.LdRd
import ConAgua.Arena.IndGrindAttr
import ConAgua.L.GrindAttr
import ConAgua.Arena.IndT.Lift
import ConAgua.Arena.IndT.BlockWM
import ConAgua.Arena.IndPartsSpec.RulePrefixAt
import ConAgua.Arena.IndPartsSpec.BlockRecNamesUnreserved
import ConAgua.Checker.NoVerdictTree
import ConRon.Bridge.Grind
import all ConAgua.Arena.IndInstall
import ConAgua.L.ModelGen

@[expose] public section

/-!
# `check_block_bound`'s contract

`block_shape_no_prop(p)` (`IndInstall.lean`): a fresh 12-word record, `p`'s words with word `8`
(`isProp`) `0`. Its model `npW` (the twelve writes `npWrites`), the record's decoding (`decBS_np`),
`npW_ok`. `check_block_bound(vis, p)`'s unified model `cbbE` and the contract `cbbRefS_of`
(`IndT/TailRef`'s `CbbRefS`): at a `boundedProp` block the constructors' stage again
(`CtorsRefS`) at the copy.
-/

noncomputable section

open ConRon.Arena
open Std.WP
open scoped Lean.Order
set_option experimental.vcgen true

namespace L.Ind

open L.Arena

/-- The twelve writes of `block_shape_no_prop` to the fresh record `q`. -/
def npWrites (m : Mem) (q p : Word) : Mem :=
  let m1 := cpyIW m q p
  let m2 := cpyIW m1 (q + 1) (p + 1)
  let m3 := cpyIW m2 (q + 2) (p + 2)
  let m4 := cpyIW m3 (q + 3) (p + 3)
  let m5 := cpyIW m4 (q + 4) (p + 4)
  let m6 := cpyIW m5 (q + 5) (p + 5)
  let m7 := cpyIW m6 (q + 6) (p + 6)
  let m8 := cpyIW m7 (q + 7) (p + 7)
  let m9 := m8.set64 IW (q + 8) 0
  let m10 := cpyIW m9 (q + 9) (p + 9)
  let m11 := cpyIW m10 (q + 10) (p + 10)
  cpyIW m11 (q + 11) (p + 11)

/-- **`block_shape_no_prop`'s model `npW`** (generated; its stores are `npWrites`). -/
l_model blockShapeNoProp_spec (p : Prog) (ha : p.lookup "iw_alloc" = some iwAlloc)
    (hp : p.lookup "block_shape_no_prop" = some blockShapeNoProp)
  fns [hp ↦ npW list]
  specs [iwAlloc_specW p ha n]
  grind [arena_grind] extra [ld64_rd_spec] simp []

/-- `npWrites` are `wsWrites` at `p`'s own sort word and the flag `0`: after the twelve writes the
record holds `wsWd`'s words. -/
theorem npWrites_get (m : Mem) (q p : Word) (hpq : p.toNat + 12 ≤ q.toNat)
    (hqs : q.toNat + 12 ≤ (m.arr64 IW).size) (hsz : (m.arr64 IW).size < 2 ^ 64) :
    WsP m q p (rdW (m.arr64 IW) (p + 6)) 0 12 (npWrites m q p) := by
  have h0 : WsP m q p (rdW (m.arr64 IW) (p + 6)) 0 0 m := ⟨rfl, fun i => by rw [ite_eq_right (by omega)]⟩
  have qk : ∀ k : Nat, k < 12 → (q + UInt64.ofNat k).toNat = q.toNat + k := by
    intro k hk
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by rw [UInt64_size_eq]; omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have cpy : ∀ (k : Nat) (hk : k < 12) (hk8 : k ≠ 8) (m' : Mem) (d e : Word)
      (hd : d = q + UInt64.ofNat k) (he : e = p + UInt64.ofNat k),
      WsP m q p (rdW (m.arr64 IW) (p + 6)) 0 k m' →
      WsP m q p (rdW (m.arr64 IW) (p + 6)) 0 (k + 1) (cpyIW m' d e) := by
    intro k hk hk8 m' d e hd he hP
    subst hd he
    refine wsP_step m q p _ 0 hpq hqs hsz k hk m' hP (q + UInt64.ofNat k)
      (rdW (m'.arr64 IW) (p + UInt64.ofNat k)) (qk k hk) ?_
    rw [wsP_rd m q p _ 0 hpq hqs hsz k m' hP k hk]
    by_cases h6 : k = 6
    · subst h6; simp [wsWd]
    · simp [wsWd, h6, hk8]
  have h1 := cpy 0 (by omega) (by omega) m q p (by simp) (by simp) h0
  have h2 := cpy 1 (by omega) (by omega) _ (q + 1) (p + 1) (by simp) (by simp) h1
  have h3 := cpy 2 (by omega) (by omega) _ (q + 2) (p + 2) (by simp) (by simp) h2
  have h4 := cpy 3 (by omega) (by omega) _ (q + 3) (p + 3) (by simp) (by simp) h3
  have h5 := cpy 4 (by omega) (by omega) _ (q + 4) (p + 4) (by simp) (by simp) h4
  have h6 := cpy 5 (by omega) (by omega) _ (q + 5) (p + 5) (by simp) (by simp) h5
  have h7 := cpy 6 (by omega) (by omega) _ (q + 6) (p + 6) (by simp) (by simp) h6
  have h8 := cpy 7 (by omega) (by omega) _ (q + 7) (p + 7) (by simp) (by simp) h7
  have h9 := wsP_step m q p _ 0 hpq hqs hsz 8 (by omega) _ h8 (q + 8) 0 (qk 8 (by omega)) (by simp [wsWd])
  have h10 := cpy 9 (by omega) (by omega) _ (q + 9) (p + 9) (by simp) (by simp) h9
  have h11 := cpy 10 (by omega) (by omega) _ (q + 10) (p + 10) (by simp) (by simp) h10
  exact cpy 11 (by omega) (by omega) _ (q + 11) (p + 11) (by simp) (by simp) h11

theorem npWrites_frame (m : Mem) (q p : Word) : MemFrame [IW] [] m (npWrites m q p) := by
  have fr : ∀ (m : Mem) (d x : Word), MemFrame [IW] [] m (m.set64 IW d x) :=
    fun m d x => MemFrame.set64 m IW (by decide) d x
  unfold npWrites cpyIW
  exact (((((((((((fr _ _ _).trans (fr _ _ _)).trans (fr _ _ _)).trans (fr _ _ _)).trans
    (fr _ _ _)).trans (fr _ _ _)).trans (fr _ _ _)).trans (fr _ _ _)).trans (fr _ _ _)).trans
    (fr _ _ _)).trans (fr _ _ _)).trans (fr _ _ _)

/-- **`block_shape_no_prop`'s model**: a fresh record of `{ bs with isProp := false }` above the old
top, its members' words `p`'s, the stage kept. -/
theorem npW_ok {vis : Word} {fe : IFEnv} {a : AState} {m m' : Mem} {p : Word}
    {r : List Word} {bs : BlockShape} (h : npW m p = some (r, m'))
    (hS : StageR vis fe m a) (hq : DecB (fun m => decBS m p.toNat) m bs) (hsl : ShapeSl m p) :
    ∃ q, r = [q] ∧ StageR vis fe m' a ∧ IWGrow m m' ∧ MemFrame [IW] [200] m m' ∧
      DecB (fun m => decBS m q.toNat) m' { bs with isProp := false } ∧ ShapeSl m' q ∧
      rdW (m'.arr64 IW) q = rdW (m.arr64 IW) p ∧ rdW (m'.arr64 IW) (q + 1) = rdW (m.arr64 IW) (p + 1) := by
  rw [npW.arm1] at h
  rcases hal : allocW m 12 with _ | ⟨q, m3⟩
  · rw [hal, npW.k_iw_alloc.none] at h; cases h
  rw [hal, npW.k_iw_alloc.arm1] at h
  change some ([q], npWrites m3 q p) = some (r, m') at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hIsz2 := hS.iw.iwSize
  have hCsz2 := hS.iw.ctl
  obtain ⟨hqe, hm3, hroom⟩ := allocW_facts hal hIsz2
  subst hm3
  have hIW3 : (allocMem m 12).arr64 IW = m.arr64 IW := allocMem_IW m 12
  have hqtop : q.toNat = iwTop m := by rw [hqe]; rfl
  have hqd : decBS (truncM m) p.toNat = some bs := hq
  have hp4 : p.toNat + 11 < iwTop m := by
    have h8 := decBS_flags hqd
    simp only [decBF, bind, Option.bind_eq_some_iff] at h8
    obtain ⟨_, _, _, _, l, hl, -⟩ := h8
    simp only [iwN, nat?, Option.map_eq_some_iff] at hl
    obtain ⟨w, hw, -⟩ := hl
    have := (truncM_iw_get hw).1
    omega
  have hpq : p.toNat + 12 ≤ q.toNat := by omega
  have hqs : q.toNat + 12 ≤ ((allocMem m 12).arr64 IW).size := by
    rw [hIW3]; simpa using hroom
  have hsz3 : ((allocMem m 12).arr64 IW).size < 2 ^ 64 := by rw [hIW3]; exact hIsz2
  have hWs := npWrites_get (allocMem m 12) q p hpq hqs hsz3
  have hfr : MemFrame [IW] [] (allocMem m 12) (npWrites (allocMem m 12) q p) := npWrites_frame _ _ _
  generalize hm' : npWrites (allocMem m 12) q p = m' at hWs hfr
  have hfr2 : MemFrame [IW] [200] m m' := ((allocMem_frame m 12).trans (hfr.mono (by simp) (by simp)))
  have htop : rdW (m'.arr64 CTL) 200 = rdW (m.arr64 CTL) 200 + 12 := by
    rw [hfr.ctl 200 (by simp), allocMem_top m 12 hCsz2]
  have hlow : ∀ i < iwTop m, (m'.arr64 IW)[i]? = (m.arr64 IW)[i]? := by
    intro i hi
    rw [hWs.2 i, ite_eq_right (by omega), hIW3]
  have hg : IWGrow m m' := iwGrow_of_frame hfr2 (N := 12) htop (by have := hroom; simp at this; omega) hIsz2 hlow
  have htopq : q.toNat + 12 ≤ iwTop m' := by
    simp only [iwTop, htop]; rw [UInt64.toNat_add]; simp
    have := hroom; simp at this; simp only [iwTop] at hqtop; omega
  have htop' : iwTop m' ≤ (m.arr64 IW).size := by
    have e : iwTop m' = iwTop m + 12 := by
      simp only [iwTop, htop]; rw [UInt64.toNat_add]; simp
      have := hroom; simp at this; simp only [iwTop] at hqtop; omega
    rw [e]; have := hroom; simp at this; omega
  have hpj : ∀ j, j < 12 → (p + UInt64.ofNat j).toNat = p.toNat + j := fun j hj => by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by rw [UInt64_size_eq]; omega)]
    exact Nat.mod_eq_of_lt (by omega)
  -- the record's cells: `p`'s, but word `8`
  have hcell : ∀ j, j < 12 → j ≠ 8 → (m'.arr64 IW)[q.toNat + j]? = (m'.arr64 IW)[p.toNat + j]? := by
    intro j hj h8
    rw [hWs.2, ite_eq_left (by omega), hWs.2 (p.toNat + j), ite_eq_right (by omega), hIW3]
    have e : q.toNat + j - q.toNat = j := by omega
    rw [e]
    have hlt : p.toNat + j < (m.arr64 IW).size := by have := hg.iw; omega
    rw [Array.getElem?_eq_getElem hlt]
    by_cases h6 : j = 6
    · subst h6; simp only [wsWd, ite_true, rdW, hIW3]
      rw [show (p + 6).toNat = p.toNat + 6 from hpj 6 (by omega), Array.getElem?_eq_getElem hlt]; rfl
    · simp only [wsWd, h6, h8, ite_false, rdW, hIW3, hpj j hj, Array.getElem?_eq_getElem hlt]; rfl
  have c8 : (m'.arr64 IW)[q.toNat + 8]? = some 0 := by
    rw [hWs.2, ite_eq_left (by omega)]; simp [wsWd]
  have hpT : ∀ j, j < 12 → p.toNat + j < iwTop m' := fun j hj => by have := hg.iw; omega
  have cT : ∀ j, j < 12 → j ≠ 8 →
      ((truncM m').arr64 IW)[q.toNat + j]? = ((truncM m').arr64 IW)[p.toNat + j]? := by
    intro j hj h8
    have e1 := truncM_iw_eq (m := m') (i := q.toNat + j) (by omega)
    have e2 := truncM_iw_eq (m := m') (i := p.toNat + j) (hpT j hj)
    simp only [iwA, aread_apply, aread_apply] at e1 e2
    rw [e1, e2]; exact hcell j hj h8
  have c8T : ((truncM m').arr64 IW)[q.toNat + 8]? = some 0 := by
    have e1 := truncM_iw_eq (m := m') (i := q.toNat + 8) (by omega); simp only [iwA, aread_apply, aread_apply] at e1
    rw [e1]; exact c8
  have hpd : decBS (truncM m') p.toNat = some bs := hq.grow (decBS_mono _) hg
  obtain ⟨-, -, -, -, h6, -, -⟩ := decBS_some hpd
  have hp6 : (p + 6).toNat = p.toNat + 6 := by rw [UInt64.toNat_add]; simp; omega
  have c6T : ((truncM m').arr64 IW)[q.toNat + 6]? = some (rdW ((truncM m').arr64 IW) (p + 6)) := by
    rw [cT 6 (by omega) (by omega)]
    simp only [rdW, hp6]
    simp only [iwH, hd?, iwA, aread_apply] at h6
    rcases e : ((truncM m').arr64 IW)[p.toNat + 6]? with _ | w
    · rw [e] at h6; simp at h6
    · simp
  have hs6 : (rdW ((truncM m').arr64 IW) (p + 6)).toNat < 2 ^ 32 ∧
      decI (rdW ((truncM m').arr64 IW) (p + 6)) = bs.resSort := by
    simp only [iwH, hd?, iwA, aread_apply] at h6
    rcases e : ((truncM m').arr64 IW)[p.toNat + 6]? with _ | w
    · rw [e] at h6; simp at h6
    · rw [e] at h6
      simp only [rdW, hp6, e, Option.getD_some]
      simp only [bind, Option.bind_some] at h6
      split at h6
      · exact ⟨by assumption, Option.some.inj h6⟩
      · cases h6
  have hdec : DecB (fun m => decBS m q.toNat) m' { bs with isProp := false } := by
    show decBS (truncM m') q.toNat = some _
    have := decBS_ws hpd hs6.1 (by simpa using cT 0 (by omega) (by omega))
      (cT 1 (by omega) (by omega)) (cT 2 (by omega) (by omega))
      (cT 3 (by omega) (by omega)) (cT 4 (by omega) (by omega))
      (cT 5 (by omega) (by omega)) (cT 7 (by omega) (by omega)) c6T c8T
      (cT 9 (by omega) (by omega)) (cT 10 (by omega) (by omega))
      (cT 11 (by omega) (by omega))
    rw [hs6.2] at this
    exact this
  have hrd : ∀ j, j < 2 → rdW (m'.arr64 IW) (q + UInt64.ofNat j) = rdW (m.arr64 IW) (p + UInt64.ofNat j) := by
    intro j hj
    have hqj : (q + UInt64.ofNat j).toNat = q.toNat + j := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by rw [UInt64_size_eq]; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [rdW]
    rw [hqj, hpj j (by omega), hcell j (by omega) (by omega), hlow (p.toNat + j) (by omega)]
  have hsl' := hsl.grow' hq hg
  refine ⟨q, rfl, stage_frame_iw hS hfr2 htop', hg, hfr2, hdec, ?_, by simpa using hrd 0 (by omega),
    by simpa using hrd 1 (by omega)⟩
  have cm : ∀ j, j < 12 → j ≠ 8 → iwN m' (q.toNat + j) = iwN m' (p.toNat + j) := by
    intro j hj h8
    simp only [iwN, nat?, iwA, aread_apply, hcell j hj h8]
  refine ⟨fun o l ho hl => ?_, fun o l ho hl => ?_, ?_⟩
  · rw [show q.toNat = q.toNat + 0 from rfl, cm 0 (by omega) (by omega)] at ho
    rw [cm 1 (by omega) (by omega)] at hl
    exact hsl'.1 o l (by simpa using ho) hl
  · rw [cm 2 (by omega) (by omega)] at ho
    rw [show q.toNat + 2 + 1 = q.toNat + 3 by omega, cm 3 (by omega) (by omega)] at hl
    exact hsl'.2.1 o l ho (by simpa [Nat.add_assoc] using hl)
  · obtain ⟨ms, hms⟩ := hsl'.2.2
    refine ⟨ms, ?_⟩
    show decAt (truncM m') _ q.toNat = some ms
    rw [decAt_congr (m := truncM m') _ (by simpa using cT 0 (by omega) (by omega)) (cT 1 (by omega) (by omega))]
    exact hms

end L.Ind

end
