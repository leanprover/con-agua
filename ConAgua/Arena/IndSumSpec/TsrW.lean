module

public import ConAgua.Arena.IndSumSpec.SumRules
public import ConAgua.Arena.IndSumSpec.TblProg
public import ConAgua.Arena.RecCheckSpec.TsrLook
import ConAgua.Arena.RecLayout.RuleDec
public import ConAgua.Arena.GrindAttr
public import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Arena.IndSim
import ConAgua.Arena.RecClassSpec.Classes
import all ConAgua.Arena.RecCheck
import all ConAgua.Arena.IndSum
import ConAgua.Arena.IndInstallSpec.DomsW
import ConAgua.Arena.IndPartsSpec.RulePrefixAt
import ConAgua.Arena.IndPosSpec.FgW
import ConAgua.Arena.RecClassSpec.MjProg
import ConAgua.Arena.RecInfoW
import ConAgua.Arena.RecLayout.CIDec
import ConAgua.L.WordOff

@[expose] public section

/-!
# TsrW

`efgW_mem`, `sumHslice_of_get`, `efW_stage`, `efgW_afr`, `efW_afr`, `nat?_shift` and the lemmas only they use.
-/

section

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- **The model of `er_from_iw(o, l)`** at exec fuel `n`. -/
l_model efF_spec (p : Prog) (hL : TsrLook p) (hpu : p.lookup "erec_put" = some erecPut)
  fns [hL.ef ↦ efF list]
  specs [erecAlloc_specW p hL.ea n, efgW_spec p hpu hL.efg n]
  grind [arena_grind]

/-- The copy loop writes the slice's words. -/
theorem efgW_mem (n : Nat) : ∀ (m m' : Mem) (q o l : Word) (r ws : List Word),
    efgW n m q o l = some (r, m') → SlR m o l ws → m' = wrER m q ws := by
  induction n with
  | zero => intro m m' q o l r ws h; simp [efgW] at h
  | succ n ih =>
  intro m m' q o l r ws h hs
  cases hs with
  | nil =>
    rw [efgW.arm1 n m q o 0 rfl] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; rfl
  | cons hl hs' =>
    rw [efgW.arm2 n m q o l hl] at h
    rcases h2 : efgW n (erecPutMem m q (rdW (m.arr64 IW) o)) (q + 1) (o + 1) (l - 1) with _ | ⟨r2, m2⟩ <;>
      rw [h2] at h
    · cases h
    simp only [efgW.k_er_from_iw_go, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    simp only [wrER]
    exact ih _ _ _ _ _ _ _ h2 (hs'.congr (erecPutMem_iw m q _))

/-- Handle words at `q, q + 1, …` of a reader decode as the handle list. -/
theorem hsliceR_of_get {k : IdxKind} {R : Nat → Option Word} : ∀ (ws : List Word) (q : Nat),
    (∀ j < ws.length, R (q + j) = ws[j]?) → (∀ w ∈ ws, w.toNat < 2 ^ 32) →
    (hslice? R q ws.length : Option (List (Idx k))) = some (ws.map decI)
  | [], q, _, _ => by simp [hslice?]
  | w :: ws, q, h, hw => by
    simp only [List.length_cons, hslice?_succ, List.map_cons]
    have h0 : R q = some w := by simpa using h 0 (by simp)
    have ih := hsliceR_of_get (k := k) ws (q + 1) (fun j hj => by
      have := h (j + 1) (by simpa using hj); rw [show q + 1 + j = q + (j + 1) by omega]; simpa using this)
      (fun v hv => hw v (by simp [hv]))
    have hw0 : w.toNat < 2 ^ 32 := hw w (by simp)
    simp [hd?, h0, hw0, ih]

/-- Handle words at `q, q + 1, …` decode as the handle list. -/
theorem sumHslice_of_get {k : IdxKind} {a : Array Word} : ∀ (ws : List Word) (q : Nat),
    (∀ j < ws.length, a[q + j]? = ws[j]?) → (∀ w ∈ ws, HW w) →
    (hslice? (aread a) q ws.length : Option (List (Idx k))) = some (ws.map decI)
  | [], q, _, _ => by simp [hslice?]
  | w :: ws, q, h, hw => by
    simp only [List.length_cons, hslice?_succ, List.map_cons]
    have h0 : a[q]? = some w := by simpa using h 0 (by simp)
    have ih := sumHslice_of_get (k := k) ws (q + 1) (fun j hj => by
      have := h (j + 1) (by simpa using hj); rw [show q + 1 + j = q + (j + 1) by omega]; simpa using this)
      (fun v hv => hw v (by simp [hv]))
    have hw0 : HW w := hw w (by simp)
    simp [hd?, aread_apply, h0, hw0, ih]

/-- **`er_from_iw` under the stage relation**: a fresh `EREC` slice holding the `IW` handle list,
decoded in the record pool. -/
theorem efW_stage {vis : Word} {fe : IFEnv} {a : AState} (n : Nat)
    {m m' : Mem} {o l : Word} {r : List Word} {kk : IdxKind} {xs : List (Idx kk)}
    (h : efF (n + 1) m o l = some (r, m'))
    (hS : StageR vis fe m a) (hd : decHL m o.toNat l.toNat = some xs) (hb : o.toNat + l.toNat ≤ iwTop m) :
    StageR vis fe m' a ∧ IWGrow m m' ∧ r.tail.headD 0 = l ∧
      hslice? (erecP m') (r.headD 0).toNat l.toNat = some xs := by
  rw [efF.arm1] at h
  rcases ha : erAllocW m l with _ | ⟨q, m1⟩ <;>
    simp only [ha, efF.k_erec_alloc.none, efF.k_erec_alloc.arm1, reduceCtorEq] at h
  rcases h2 : efgW n m1 q o l with _ | ⟨r2, m2⟩ <;>
    simp only [h2, efF.k_er_from_iw_go.none, efF.k_er_from_iw_go.arm1, reduceCtorEq] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨ws, hws, rfl, hw32⟩ := slR_of_decHL m l.toNat o.toNat xs hd
    (by have := hS.lt64 (x := iwTop m) (Nat.le_refl _); omega)
  simp only [UInt64.ofNat_toNat] at hws
  obtain ⟨-, hf1, -⟩ := erAllocW_spec ha hS.iw
  have hI1 : m1.arr64 IW = m.arr64 IW := hf1.arr IW (by simp) (by decide)
  rw [efgW_mem n m1 m2 q o l r2 ws h2 (hws.congr hI1)]
  have hlen := hws.length
  obtain ⟨hS1, hg1, -, -, -, -, hget⟩ := erRec_stage ha hS ws hlen.symm
  refine ⟨hS1, hg1, rfl, ?_⟩
  simp only [List.headD_cons]
  rw [← hlen]
  exact hsliceR_of_get ws q.toNat hget hw32

/-! ## The walk memos across the table's steps -/

theorem efgW_afr : ∀ (n : Nat) (m m' : Mem) (q o l : Word) (r : List Word),
    efgW n m q o l = some (r, m') → AFr m m'
  | 0, _, _, _, _, _, _, h => by simp [efgW] at h
  | n + 1, m, m', q, o, l, r, h => by
    simp only [efgW, efgW.k_er_from_iw_go.eq_def] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact AFr.refl _
    · refine AFr.trans (AFr.of_frame (erecPutMem_frame m q (rdW (m.arr64 IW) o))) ?_
      afr_auto h [efgW_afr n _ _ _ _ _ _]

theorem efW_afr {n : Nat} {m m' : Mem} {o l : Word} {r : List Word} (h : efF (n + 1) m o l = some (r, m')) :
    AFr m m' := by
  simp only [efF, efF.k_erec_alloc.eq_def, efF.k_er_from_iw_go.eq_def] at h
  afr_auto h [erAllocW_afr, efgW_afr _ _ _ _ _ _ _]

end L.Ind

end

end

section

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

local notation "V" => ConLeche.CheckMode.verified

/-! ## Rule records at another address -/

/-- A rule record whose plain fields are copied and whose fire is a NESTED one at slices the new
reader decodes. -/
theorem decRule_nested {R R' : Nat → Option Word} {q q' : Nat} {rl : IRecRule} {lo ll po pl : Word}
    {lvls : List LIdx} {pins : List EIdx} (h : decRule R q = some rl)
    (h0 : R' q' = R q) (h1 : R' (q' + Rule.nfields.toNat) = R (q + Rule.nfields.toNat))
    (h8 : R' (q' + Rule.rhs.toNat) = R (q + Rule.rhs.toNat))
    (h3 : R' (q' + Rule.fire.toNat) = some 1) (h4 : R' (q' + Rule.lvlsOff.toNat) = some lo)
    (h5 : R' (q' + Rule.lvlsLen.toNat) = some ll) (h6 : R' (q' + Rule.pinsOff.toNat) = some po)
    (h7 : R' (q' + Rule.pinsLen.toNat) = some pl)
    (hl : hslice? R' lo.toNat ll.toNat = some lvls) (hp : hslice? R' po.toNat pl.toNat = some pins) :
    decRule R' q' = some { rl with fire := .nested lvls pins } :=
  decRule_refire h h0 h1 h8 ⟨by simp [nat?, h3],
    hlist?_of h4 (by rw [Nat.add_assoc, ← Rule.lvlsLen_toNat]; exact h5) hl,
    hlist?_of h6 (by rw [Nat.add_assoc, ← Rule.pinsLen_toNat]; exact h7) hp⟩

/-- `x` is at none of the `k` places `q, q + 1, …` (the tagged addresses `erec_put` writes). -/
def ErApart (q : Word) (k : Nat) (x : Word) : Prop :=
  ∀ j < k, erTier x ≠ erTier (q + UInt64.ofNat j) ∨ erOff x ≠ erOff (q + UInt64.ofNat j)

theorem ErApart.mono {q x : Word} {k k' : Nat} (h : ErApart q k x) (hk : k' ≤ k) : ErApart q k' x :=
  fun j hj => h j (by omega)

theorem decPL_rl_grow {m m' : Mem} (hg : IWGrow m m') {o l : Nat} {rules : List IRecRule}
    (hb : o + l ≤ iwTop m) (hd : decPL m (rlDec m) o l = some rules) : decPL m' (rlDec m') o l = some rules := by
  rw [decPL_eq_bind] at hd ⊢
  rcases hps : decNL m o l with _ | ps <;> rw [hps] at hd
  · cases hd
  have hps' : decNL m' o l = some ps := by
    rw [← hps]; simp only [decNL]; apply L.Ind.mapM_congr_of; intro j hj
    simp only [iwN, nat?, iwA, aread_apply, aread_apply]; rw [hg.iwGet _ (by simp at hj; omega)]
  rw [hps']
  simp only [Option.bind_some] at hd ⊢
  exact ArrExt.mapM (fun _ _ hy => (IWGrow.ext hg).decRule hy) _ _ hd

theorem poolSmall_of_stage {vis : Word} {fe : IFEnv} {m : Mem} {a : AState}
    (h : StageR vis fe m a) : PoolSmall m := by
  have := h.check.arena.base.lit.1.cap
  unfold PoolSmall; omega

end L.Ind

end

end
