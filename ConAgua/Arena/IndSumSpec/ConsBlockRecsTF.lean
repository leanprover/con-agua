module

public import ConAgua.Arena.IndSumSpec.TsrW
public import ConAgua.Arena.RecGenSpec.DecRR
public import ConAgua.Arena.RecLayout.RuleDec
import ConAgua.Arena.RecLayout.CIDec
public import ConAgua.Arena.IndPartsSpec.PartsConsPL
public import ConAgua.Arena.GrindAttr
public import ConAgua.Arena.IndGrindAttr
public import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Arena.IndPartsSpec.RulePrefixAt
import ConAgua.Arena.IndSumSpec.ConsSumCtors
public import ConAgua.Arena.RecInfoW
import ConAgua.Arena.RecClassSpec.MjProg
import ConAgua.Arena.IndInstallSpec.InstallIwB
import all ConAgua.Arena.IndParts
import all ConAgua.Arena.IndSum
import all ConAgua.Arena.RecCheck

@[expose] public section

/-!
# ConsBlockRecsTF: the recursor records' builders

The models and stage lemmas of the recursor records' writers: `rec_info_rec` (a 10-word `.recInfo`
record at `erec_put`), the shape's per-recursor reads (`block_shape_major_idx_at`,
`block_shape_rule_prefix_at`), `rec_k_expected` (`rkW_ok`), and a record consed onto a slice of
`EREC` record pointers (`consW_ci`). (`block_rec_infos_tf`, which built the generated family with
its rules, went with the twin's `blockRecInfosTF`.)
-/

section

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-! ## `check_struct_proj_table_scoped` -/

/-- **The model of `check_struct_proj_table_scoped(vis, nP, lo, ll, bO, bL)`** at exec fuel `n`,
reading `all_level_params_defined` through `c` (`stubCall`: the stub contract; `realCall p`: the
program's own call, `IndRealSctC.lean`). -/
l_model sctW_spec (p : Prog) (hb : BvbProg p) (hf : HfF p) (hcr : CrfF p)
    (hp : p.lookup "check_struct_proj_table_scoped" = some checkStructProjTableScopedL)
    (c : CallM) (hc : CallSpec p c)
  fns [hp ↦ sctW list]
  specs [hffF_spec p hf n, hc n "all_level_params_defined", crfF_spec p hcr n, lbbF_spec p hb n]
  grind [arena_grind]

/-- The twin's per-body scoping test (`checkStructProjTable`'s `allM` body, verbatim). -/
def scopeT (fe : IFEnv) (lps : List NIdx) (nP : Nat) (b : EIdx) : AM Bool := do
  pure (!(← hasFvarFast coreWalkFuel b) &&
    (← allLevelParamsDefined lps b) &&
    (← constsResolveFFast fe b) &&
    (← looseBVarsBoundedFast coreWalkFuel (nP + 1) b))

theorem sumB01 {r : Word} {b : Bool} (h : (r != 0) = b) (hl : r.toNat ≤ 1) :
    (r = 1 ↔ b = true) ∧ (r = 0 ↔ b = false) := by
  subst h
  have : r = 0 ∨ r = 1 := by
    rcases (show r.toNat = 0 ∨ r.toNat = 1 by omega) with h | h
    · exact .inl (UInt64.toNat_inj.mp (by simpa using h))
    · exact .inr (UInt64.toNat_inj.mp (by simpa using h))
  rcases this with rfl | rfl <;> decide

end L.Ind

end

end

section

noncomputable section

/-!
# `RecCheck`: `targetMajorNfs` (lane `indproofs3`, helper `rec`)

The walk's recorded constructor normal forms of a class. L (D18): the loop became the twin's list
recursion (the tail first, so the class-match calls fire from the last entry to the first), each
kept entry `sl_cons`ed onto the kept tail (a copy, so the result is a pointer slice decoded below
the tops). Callees: `ctors_have_name` (helper `recb`'s `chnW`), `target_class_match`
(`RecCheckSpec/TcmLook`), `sl_cons`.
-/

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

local notation "V" => ConLeche.CheckMode.verified

/-- The head of a pointer slice decoded below the tops. -/
theorem PSlR.uncons {α : Type} {f : Mem → Nat → Option α} {xs : List α} {o l : Word} {m : Mem}
    (h : PSlR f xs o l m) (hl : l ≠ 0) (_hsz : (m.arr64 IW).size < 2 ^ 64) :
    ∃ x ys, xs = x :: ys ∧ DecB (fun m' => f m' (rdW (m.arr64 IW) o).toNat) m x ∧
      PSlR f ys (o + 1) (l - 1) m := by
  obtain ⟨hd, hb⟩ := h
  have hb64 : o.toNat + l.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hb (Nat.lt_of_le_of_lt (by
    simp only [iwTop]; exact Nat.le_refl _) (rdW (m.arr64 CTL) 200).toNat_lt)
  obtain ⟨eo, el, hl0⟩ := slice_step hl hb64
  obtain ⟨l', hl'⟩ : ∃ l', l.toNat = l' + 1 := ⟨l.toNat - 1, by omega⟩
  have hd' : decPL (truncM m) (f (truncM m)) o.toNat (l' + 1) = some xs := by rw [← hl']; exact hd
  obtain ⟨pp, x, ys, rfl, hp, hx, hys⟩ := decPL_cons hd'
  obtain ⟨-, hpm⟩ := L.Ind.iwN_truncM_some hp
  have hr := (iwN_rdW hpm (by omega)).1
  rw [UInt64.ofNat_toNat] at hr
  refine ⟨x, ys, rfl, ?_, ?_, ?_⟩
  · show f (truncM m) (rdW (m.arr64 IW) o).toNat = some x
    rw [hr, UInt64.toNat_ofNat_of_lt' (iwN_rdW hpm (by omega)).2]; exact hx
  · show decPL (truncM m) (f (truncM m)) (o + 1).toNat (l - 1).toNat = some ys
    rw [eo, el, hl']; exact hys
  · rw [eo, el]; omega

end L.Ind

end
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

/-- The lookups of the recursor records' builders (`rec_info_rec`, the shape's per-recursor
reads, `rec_k_expected`). -/
structure CbrLook (p : Prog) : Prop where
  tsr : TsrLook p
  rp : RecProg p
  rir : p.lookup "rec_info_rec" = some recInfoRec
  mi : p.lookup "block_shape_major_idx_at" = some blockShapeMajorIdxAt
  rpa : p.lookup "block_shape_rule_prefix_at" = some blockShapeRulePrefixAt
  rke : p.lookup "rec_k_expected" = some recKExpected

/-! ## Records at shifted addresses -/

theorem ofNat_shift (q : Word) (a j : Nat) : q + UInt64.ofNat a + UInt64.ofNat j = q + UInt64.ofNat (a + j) := by
  rw [UInt64.ofNat_add]; ac_rfl

theorem ErApart.shift {q x : Word} {a k : Nat} (h : ErApart q (a + k) x) : ErApart (q + UInt64.ofNat a) k x :=
  fun j hj => by rw [ofNat_shift]; exact h (a + j) (by omega)

/-- `EREC⦃x⦄` across an image's stores elsewhere. -/
theorem erRd_wrERo_ne : ∀ (ws : List (Option Word)) (m : Mem) (q x : Word), ErApart q ws.length x →
    erRd (wrERo m q ws) x = erRd m x
  | [], _, _, _, _ => rfl
  | none :: ws, m, q, x, h => by
    simp only [wrERo]
    exact erRd_wrERo_ne ws _ (q + 1) x (fun j hj => by
      have := h (j + 1) (by simp; omega)
      rwa [show q + UInt64.ofNat (j + 1) = q + 1 + UInt64.ofNat j by rw [UInt64.ofNat_add]; ac_rfl] at this)
  | some w :: ws, m, q, x, h => by
    simp only [wrERo]
    rw [erRd_wrERo_ne ws _ (q + 1) x (fun j hj => by
      have := h (j + 1) (by simp; omega)
      rwa [show q + UInt64.ofNat (j + 1) = q + 1 + UInt64.ofNat j by rw [UInt64.ofNat_add]; ac_rfl] at this)]
    exact erRd_erecPutMem_ne (by simpa using h 0 (by simp))

theorem mapM_range_some {α : Type} : ∀ (xs : List α) (f : Nat → Option α),
    (∀ j (hj : j < xs.length), f j = some xs[j]) → (List.range xs.length).mapM f = some xs
  | [], f, _ => rfl
  | x :: xs, f, h => by
    simp only [List.length_cons, List.range_succ_eq_map, List.mapM_cons, List.mapM_map]
    have h0 : f 0 = some x := h 0 (by simp)
    have ih := mapM_range_some xs (f ∘ Nat.succ) (fun j hj => h (j + 1) (by simp; omega))
    simp only [h0, Option.bind_eq_bind, Option.bind_some]
    rw [ih]; rfl

/-! ## `rec_info_rec` -/

l_model ri_spec (p : Prog) (hL : CbrLook p) (hpu : p.lookup "erec_put" = some erecPut)
  fns [hL.rir ↦ riW]
  specs [erecAlloc_specW p hL.tsr.ea n, erecPut_specM p hpu n]
  grind [arena_grind]

/-- `riW` by its memory `recInfoMem`. -/
theorem riW_eq (m : Mem) (cv mi rp isK reo rel : Word) : riW m cv mi rp isK reo rel =
    match erAllocW m CI.recSize with
    | none => none
    | some (q, m1) =>
      if 4294967296 ≤ erRd (recInfoMem m1 q cv mi rp isK reo rel) (q + (CI.cv + CV.name)) then none
      else some (q, recInfoMem m1 q cv mi rp isK reo rel) := by
  rw [riW.arm1]; rcases erAllocW m CI.recSize with _ | ⟨q, m1⟩ <;> rfl

/-- **`rec_info_rec` under the stage relation**: a fresh `.recInfo` record of the constant at `cq`,
its K flag `isK != 0` and its rules the run `(reo, rel)`. -/
theorem riRec_stage {vis : Word} {fe : IFEnv} {a : AState}
    {m m' : Mem} {cq mi rp isK reo rel q : Word} {cv : IConstantVal} {rules : List IRecRule}
    (h : riW m cq mi rp isK reo rel = some (q, m'))
    (hS : StageR vis fe m a) (hcv : decCV (erecP m) cq.toNat = some cv)
    (hru : decRules (erecP m) reo.toNat rel.toNat = some rules) :
    StageR vis fe m' a ∧ IWGrow m m' ∧
      decCI (erecP m') q.toNat = some (.recInfo cv mi.toNat rp.toNat (isK != 0) rules) := by
  rcases h1 : erAllocW m CI.recSize with _ | ⟨q1, m1⟩
  · simp [riW_eq, h1] at h
  have e : riW m cq mi rp isK reo rel = if 4294967296 ≤ erRd (recInfoMem m1 q1 cq mi rp isK reo rel) (q1 + (CI.cv + CV.name))
      then none else some (q1, recInfoMem m1 q1 cq mi rp isK reo rel) := by simp [riW_eq, h1]
  rw [e] at h
  split at h
  · cases h
  obtain ⟨rfl, rfl⟩ : q1 = q ∧ recInfoMem m1 q1 cq mi rp isK reo rel = m' := by simpa using h
  exact recInfo_stage h1 hS hcv hru

/-! ## The `abstract1` memo -/

theorem recInfoMem_frame (m : Mem) (q cv mi rp isK reo rel : Word) :
    MemFrame [EREC, tier1 EREC] [] m (recInfoMem m q cv mi rp isK reo rel) := by
  simp only [recInfoMem]
  repeat' refine MemFrame.trans ?_ (erecPutMem_frame _ _ _)
  exact MemFrame.refl _ _ _

theorem riW_afr {m m' : Mem} {cv mi rp isK reo rel q : Word}
    (h : riW m cv mi rp isK reo rel = some (q, m')) : AFr m m' := by
  simp only [riW_eq] at h
  split at h; · cases h
  rename_i q1 m1 h1
  split at h; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
  exact (erAllocW_afr h1).trans (AFr.of_frame (recInfoMem_frame _ _ _ _ _ _ _ _))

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

theorem decRR_mono (p : Nat) : OMono (fun m => decRR m p) := by
  unfold decRR
  repeat' (first
    | exact OMono.const _
    | apply OMono.iwN
    | apply OMono.decHL
    | apply OMono.decCVp
    | apply OMono.decAt
    | apply decTM_mono
    | apply OMono.bind
    | intro _)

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

/-! ## The major index and rule prefix of recursor `r` -/

def bmjW (m : Mem) (q r : Word) : Word :=
  if rdW (m.arr64 IW) (q + 3) ≤ r then 0
  else rdW (m.arr64 IW) (rdW (m.arr64 IW) (rdW (m.arr64 IW) (q + 2) + r) + 2)

def brpW (m : Mem) (q r : Word) : Word :=
  if rdW (m.arr64 IW) (q + 3) ≤ r then 0
  else rdW (m.arr64 IW) (rdW (m.arr64 IW) (rdW (m.arr64 IW) (q + 2) + r) + 1)

theorem mj_spec (p : Prog) (hp : p.lookup "block_shape_major_idx_at" = some blockShapeMajorIdxAt) (n : Nat)
    (s₀ : St) (q r : Word) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "block_shape_major_idx_at" [q, r]
    ⦃fun res s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ res.headD 0 = bmjW s₀.mem q r; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, blockShapeMajorIdxAt]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, arena_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64] <;>
      finish [bmjW, rdW_eq]

theorem rp_spec (p : Prog) (hp : p.lookup "block_shape_rule_prefix_at" = some blockShapeRulePrefixAt) (n : Nat)
    (s₀ : St) (q r : Word) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "block_shape_rule_prefix_at" [q, r]
    ⦃fun res s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ res.headD 0 = brpW s₀.mem q r; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, blockShapeRulePrefixAt]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, arena_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64] <;>
      finish [brpW, rdW_eq]

/-- The models at a shape record decoded below the tops. -/
theorem bmjW_rpW_eq {m : Mem} {q r : Word} {bs : BlockShape} (hq : DecB (fun m => decBS m q.toNat) m bs)
    (hsz : (m.arr64 IW).size < 2 ^ 64) :
    (bmjW m q r).toNat = bs.majorIdxAt r.toNat ∧ (brpW m q r).toNat = bs.rulePrefixAt r.toNat := by
  have h' : decBS (truncM m) q.toNat = some bs := hq
  obtain ⟨-, hrecs, -⟩ := decBS_some h'
  obtain ⟨o, l, ho, hl, hd⟩ := decAt_some hrecs
  obtain ⟨-, hom⟩ := L.Ind.iwN_truncM_some ho
  obtain ⟨hlt3, hlm⟩ := L.Ind.iwN_truncM_some hl
  obtain ⟨e2, t2⟩ := rec2RdN (w := q) (k := 2) hom hsz
  obtain ⟨e3, t3⟩ := rec2RdN (w := q) (k := 3) (by simpa using hlm) hsz
  simp only [show UInt64.ofNat 2 = (2 : Word) from rfl, show UInt64.ofNat 3 = (3 : Word) from rfl] at e2 e3
  have hlen := decPL_length (truncM m) hd
  unfold bmjW brpW BlockShape.majorIdxAt BlockShape.rulePrefixAt
  rw [e3, e2]
  by_cases hle : UInt64.ofNat l ≤ r
  · rw [ite_eq_left hle, ite_eq_left hle]
    have : bs.recs[r.toNat]? = none := by
      rw [List.getElem?_eq_none_iff, hlen]; have := UInt64.le_iff_toNat_le.mp hle; rw [t3] at this; exact this
    rw [this]; exact ⟨rfl, rfl⟩
  rw [ite_eq_right hle, ite_eq_right hle]
  have hrl : r.toNat < l := by
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle); rwa [t3] at this
  obtain ⟨v, rc, hv, hrc, hget⟩ := decPL_get l o bs.recs hd r.toNat hrl
  rw [hget]
  obtain ⟨hvt, hvm⟩ := L.Ind.iwN_truncM_some hv
  have hor : (UInt64.ofNat o + r).toNat = o + r.toNat := by
    rw [UInt64.toNat_add, t2]; exact Nat.mod_eq_of_lt (by
      have := (rdW (m.arr64 CTL) 200).toNat_lt; simp only [iwTop] at hvt; omega)
  have hrd := iwN_rdW hvm (by have := (rdW (m.arr64 CTL) 200).toNat_lt; simp only [iwTop] at hvt; omega)
  have e : UInt64.ofNat (o + r.toNat) = UInt64.ofNat o + r := by
    apply UInt64.toNat_inj.mp; rw [hor]; simp; have := (rdW (m.arr64 CTL) 200).toNat_lt
    simp only [iwTop] at hvt; omega
  rw [e] at hrd
  rw [hrd.1]
  obtain ⟨-, hrP, hmI, -, -⟩ := decRS_some hrc
  obtain ⟨-, hrPm⟩ := L.Ind.iwN_truncM_some hrP
  obtain ⟨-, hmIm⟩ := L.Ind.iwN_truncM_some hmI
  have hvv : (UInt64.ofNat v : Word).toNat = v := UInt64.toNat_ofNat_of_lt' hrd.2
  obtain ⟨e1', t1'⟩ := rec2RdN (w := UInt64.ofNat v) (k := 1) (by rw [hvv]; exact hrPm) hsz
  obtain ⟨e2', t2'⟩ := rec2RdN (w := UInt64.ofNat v) (k := 2) (by rw [hvv]; exact hmIm) hsz
  simp only [show UInt64.ofNat 1 = (1 : Word) from rfl, show UInt64.ofNat 2 = (2 : Word) from rfl] at e1' e2'
  exact ⟨by rw [e2', t2'], by rw [e1', t1']⟩

/-! ## `rec_k_expected` -/

l_model rk_spec (p : Prog) (hL : CbrLook p)
  fns [hL.rke ↦ rkW ro]
  specs []
  grind [arena_grind]

/-- **`rec_k_expected` is `recKExpected`** at a shape and a target major decoded below the tops. -/
theorem rkW_ok {m : Mem} {p M : Word} {bs : BlockShape} {TM : TargetMajor}
    (hbs : DecB (fun m => decBS m p.toNat) m bs) (hM : DecB (fun m => decTM m M.toNat) m TM)
    (hsz : (m.arr64 IW).size < 2 ^ 64) :
    ∃ w, rkW m p M = some w ∧ (w != 0) = ConRon.Arena.recKExpected bs TM := by
  have hM0 : decTM (truncM m) M.toNat = some TM := hM
  simp only [decTM, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hM0
  obtain ⟨i0, -, l0, -, ds0, -, nP, -, nI, -, cs, hcs, k8, hk8, nfs0, -, pf0, -, hTM⟩ := hM0
  have eCs : TM.ctors = cs := by rw [← hTM]
  have eMem : TM.member = decON k8 := by rw [← hTM]
  obtain ⟨co, cl, hco, hcl, hcsd⟩ := decAt_some hcs
  obtain ⟨-, hcom⟩ := L.Ind.iwN_truncM_some hco
  obtain ⟨-, hclm⟩ := L.Ind.iwN_truncM_some hcl
  obtain ⟨-, hk8m⟩ := L.Ind.iwN_truncM_some hk8
  obtain ⟨e6, t6⟩ := rec2RdN (w := M) (k := 6) hcom hsz
  obtain ⟨e7, t7⟩ := rec2RdN (w := M) (k := 7) (by simpa [Nat.add_assoc] using hclm) hsz
  obtain ⟨e8, t8⟩ := rec2RdN (w := M) (k := 8) hk8m hsz
  simp only [show UInt64.ofNat 6 = (6 : Word) from rfl, show UInt64.ofNat 7 = (7 : Word) from rfl,
    show UInt64.ofNat 8 = (8 : Word) from rfl] at e6 e7 e8
  have hbs0 : decBS (truncM m) p.toNat = some bs := hbs
  obtain ⟨hmem, -, -, -, -, -, hprop⟩ := decBS_some hbs0
  obtain ⟨mo, ml, -, hml, hmd⟩ := decAt_some hmem
  obtain ⟨-, hmlm⟩ := L.Ind.iwN_truncM_some hml
  obtain ⟨e1, t1⟩ := rec2RdN (w := p) (k := 1) hmlm hsz
  have ek : bs.k = ml := by
    have := decPL_length _ hmd; simp only [BlockShape.k]; exact this
  have eP := installIwB (k := 8) hprop hsz
  simp only [show UInt64.ofNat 1 = (1 : Word) from rfl, show UInt64.ofNat 8 = (8 : Word) from rfl] at e1 eP
  unfold rkW ConRon.Arena.recKExpected
  rw [e8, e7, eMem, eCs]
  by_cases hk0 : k8 = 0
  · subst hk0
    exact ⟨0, by simp, by simp [decON]⟩
  have hk8' : UInt64.ofNat k8 ≠ (0 : Word) := fun e => hk0 (by rw [← t8, e]; rfl)
  simp only [hk8', ↓reduceIte]
  have hlen : cs.length = cl := decPL_length _ hcsd
  by_cases hc1 : cl = 1
  · subst hc1
    obtain ⟨cp, c, ys, rfl, hcp, hc, hys⟩ := decPL_cons (l := 0) hcsd
    have : ys = [] := by have := decPL_length _ hys; simpa using this
    subst this
    obtain ⟨-, hcpm⟩ := L.Ind.iwN_truncM_some (i := (UInt64.ofNat co : Word).toNat + 0) (by rw [t6]; simpa using hcp)
    obtain ⟨e9, t9⟩ := rec2RdN (w := UInt64.ofNat co) (k := 0) hcpm hsz
    simp only [decCN, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
    obtain ⟨_, -, cv, -, nF, hnF, hceq⟩ := hc
    subst hceq
    obtain ⟨-, hnFm⟩ := L.Ind.iwN_truncM_some (i := (UInt64.ofNat cp : Word).toNat + 1) (by rw [t9]; exact hnF)
    obtain ⟨e10, t10⟩ := rec2RdN (w := UInt64.ofNat cp) (k := 1) hnFm hsz
    simp only [show UInt64.ofNat 0 = (0 : Word) from rfl, show UInt64.ofNat 1 = (1 : Word) from rfl,
      UInt64.add_zero] at e9 e10
    have h1' : ¬ (UInt64.ofNat 1 : Word) ≠ 1 := by decide
    simp only [h1', ↓reduceIte]
    rw [e6, e9, e10, e1]
    refine ⟨_, rfl, ?_⟩
    simp only [decON, hk0, ite_false, ek]
    rw [← eP, ← t1, ← t10]
    generalize (UInt64.ofNat ml : Word) = a
    generalize (UInt64.ofNat nF : Word) = b
    generalize rdW (m.arr64 IW) (p + 8) = c
    have ha' : a.toNat = 1 ↔ a = 1 := by rw [← UInt64.toNat_inj]; rfl
    have hb' : b.toNat = 0 ↔ b = 0 := by rw [← UInt64.toNat_inj]; rfl
    by_cases ha : a = 1 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc, ha', hb']
  · have h7 : (UInt64.ofNat cl : Word) ≠ 1 := by
      intro e; apply hc1; rw [← t7, e]; rfl
    simp only [ne_eq, h7, not_false_eq_true, ↓reduceIte]
    refine ⟨0, rfl, ?_⟩
    simp only [decON, hk0, ite_false]
    match cs, hlen with
    | [], _ => rfl
    | [_], h => exact absurd h.symm hc1
    | _ :: _ :: _, _ => rfl

/-! ## Slices of constant records -/

/-- A record pointer consed onto a slice of `EREC` record pointers (`sl_cons`). -/
theorem consW_ci {vis : Word} {fe : IFEnv} {a : AState}
    {n : Nat} {m m' : Mem} {x o l : Word} {r : List Word} {cis : List IConstantInfo} {ci : IConstantInfo}
    (h : consW n m x o l = some (r, m')) (hS : StageR vis fe m a) (hb : o.toNat + l.toNat ≤ iwTop m)
    (hd : decPL m (decCI (erecP m)) o.toNat l.toNat = some cis) (hx : decCI (erecP m) x.toNat = some ci) :
    decPL m' (decCI (erecP m')) (r.headD 0).toNat (r.tail.headD 0).toNat = some (ci :: cis) ∧
      (r.headD 0).toNat + (r.tail.headD 0).toNat = iwTop m' ∧ StageR vis fe m' a ∧ IWGrow m m' := by
  rw [decPL_eq_bind] at hd
  rcases hps : decNL m o.toNat l.toNat with _ | ps <;> rw [hps] at hd
  · cases hd
  simp only [Option.bind_some] at hd
  obtain ⟨hS', hg, hd', ht'⟩ := consW_stageN h hS hb hps
  have hext := IWGrow.ext hg
  refine ⟨?_, ht', hS', hg⟩
  rw [decPL_eq_bind, hd']
  simp only [Option.bind_some, List.mapM_cons]
  rw [show decCI (erecP m') x.toNat = some ci from hext.decCI hx,
    ArrExt.mapM (f := decCI (erecP m)) (g := decCI (erecP m')) (fun _ _ hy => hext.decCI hy) _ _ hd]
  rfl

/-- A slice of `EREC` record pointers below the `IW` top, across pool growth. -/
theorem decPL_ci_grow {m m' : Mem} (hg : IWGrow m m') {o l : Nat} {cis : List IConstantInfo}
    (hb : o + l ≤ iwTop m) (hd : decPL m (decCI (erecP m)) o l = some cis) :
    decPL m' (decCI (erecP m')) o l = some cis := by
  rw [decPL_eq_bind] at hd ⊢
  rcases hps : decNL m o l with _ | ps <;> rw [hps] at hd
  · cases hd
  have hps' : decNL m' o l = some ps := by
    rw [← hps]; simp only [decNL]; apply L.Ind.mapM_congr_of; intro j hj
    simp only [iwN, nat?, iwA, aread_apply, aread_apply]; rw [hg.iwGet _ (by simp at hj; omega)]
  rw [hps']
  simp only [Option.bind_some] at hd ⊢
  exact ArrExt.mapM (fun _ _ hy => (IWGrow.ext hg).decCI hy) _ _ hd

end L.Ind

end

end
