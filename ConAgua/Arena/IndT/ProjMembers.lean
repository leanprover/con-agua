module

public import ConAgua.Arena.IndT.BlockC
public import ConAgua.Arena.IndPartsSpec.FlagsAt
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.IndGrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Arena.IndSumSpec.SoaW
import ConAgua.Arena.IndSumSpec.ConsBlockRecsTF
import ConAgua.Arena.IndPartsSpec.PartsConsPL
import ConAgua.Arena.IndRealAbs
import ConAgua.Checker.NoVerdictTree
import ConAgua.Arena.IndT.Lift
import all ConAgua.Arena.IndParts

@[expose] public section

/-!
# ProjMembers: `block_shape_proj_members` refines `ConRon.Arena.BlockShape.projMembers`

`block_shape_proj_allowed(p, i)` is `BlockShape.projAllowed` (`bpaW_ok`, through
`block_shape_flags_at`); `proj_members_from(p, i, o, l)` is `projMembersFrom` (`pmfW_ok`, a fresh
slice consed on the way out); `block_shape_proj_members(p)` is `BlockShape.projMembers`
(`bpmW_ok`). `pmRefS_of`: `IndT/BlockC`'s contract `PmRefS`.
-/

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- The lookups of `block_shape_proj_members` and its callees. -/
structure PmLook (p : Prog) : Prop where
  derived : p.lookup "block_shape_derived_flags" = some blockShapeDerivedFlags
  flagsAt : p.lookup "block_shape_flags_at" = some blockShapeFlagsAt
  pa : p.lookup "block_shape_proj_allowed" = some blockShapeProjAllowed
  pmf : p.lookup "proj_members_from" = some projMembersFrom
  pm : p.lookup "block_shape_proj_members" = some blockShapeProjMembers
  alloc : p.lookup "iw_alloc" = some iwAlloc
  copy : p.lookup "iw_copy" = some iwCopy
  cons : p.lookup "sl_cons" = some slCons

/-- **`block_shape_proj_allowed`'s model `bpaW`** (generated, read-only). -/
l_model bpaW_spec (p : Prog) (hL : PmLook p)
  fns [hL.pa ↦ bpaW ro]
  specs [faW_spec p hL.derived hL.flagsAt n]
  grind [arena_grind]

/-- **`proj_members_from`'s model `pmfW`** (generated). -/
l_model pmfW_spec (p : Prog) (hL : PmLook p)
  fns [hL.pmf ↦ pmfW list]
  specs [bpaW_spec p hL n, slCons_specW p hL.alloc hL.copy hL.cons n]
  grind [arena_grind]

/-- **`block_shape_proj_members`'s model `bpmW`** (generated). -/
l_model bpmW_spec (p : Prog) (hL : PmLook p)
  fns [hL.pm ↦ bpmW list]
  specs [pmfW_spec p hL n]
  grind [arena_grind]

/-- **`block_shape_proj_allowed` is `BlockShape.projAllowed`**. -/
theorem bpaW_ok {m : Mem} {q i w : Word} {bs : BlockShape}
    (hq : decBS (truncM m) q.toNat = some bs) (h : bpaW m q i = some w) :
    (w != 0) = bs.projAllowed i.toNat := by
  obtain ⟨f, hf⟩ := faW_some m q i
  unfold bpaW at h
  rw [hf] at h
  simp only [bpaW.k_block_shape_flags_at, Option.some.injEq] at h
  subst h
  have hfo := flagsOfWord_proj (faW_ok hq hf)
  unfold BlockShape.projAllowed
  by_cases h4 : f &&& 4 ≠ 0
  · simp [h4, hfo.mp h4]
  · have : (bs.flagsAt i.toNat).hasProjections = false := by
      cases e : (bs.flagsAt i.toNat).hasProjections
      · rfl
      · exact absurd (hfo.mpr e) h4
    simp [h4, this]

/-- **`proj_members_from` is `projMembersFrom`**: the members slice decoded below the tops; a fresh
slice of the members that may have projections, the pool's other arrays untouched. -/
theorem pmfW_ok {vis : Word} {fe : IFEnv} {a : AState} (pp : Word) (bs : BlockShape) (n : Nat) :
    ∀ (m m' : Mem) (i o l : Word) (ms : List MemberShape) (r : List Word),
    pmfW n m pp i o l = some (r, m') → StageR vis fe m a → DecB (fun m => decBS m pp.toNat) m bs →
    PSlR0 decMS ms o l m → i.toNat + l.toNat < 2 ^ 64 →
    StageR vis fe m' a ∧ IWGrow m m' ∧ MemFrame [IW] [200] m m' ∧
      PSlR decMS (ConRon.Arena.projMembersFrom bs i.toNat ms) (r.headD 0) (r.tail.headD 0) m' := by
  induction n with
  | zero => intro m m' i o l ms r h; simp [pmfW] at h
  | succ n ih =>
  intro m m' i o l ms r h hS hbs hms hil
  by_cases hl : l = 0
  · rw [pmfW.arm1 n m pp i o l hl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain rfl := hms.nil hl
    exact ⟨hS, IWGrow.refl _, MemFrame.refl _ _ _, by simpa [ConRon.Arena.projMembersFrom] using PSlR.nil decMS m⟩
  rw [pmfW.arm2 n m pp i o l hl] at h
  have hsz := hS.iw.iwSize
  have hbs0 : decBS (truncM m) pp.toNat = some bs := hbs
  obtain ⟨x, ms', rfl, hx, hms'⟩ := (hms.pslr hl).uncons hl hsz
  rcases hpa : bpaW m pp i with _ | b
  · rw [hpa] at h; simp [pmfW.k_block_shape_proj_allowed] at h
  have hb := bpaW_ok hbs0 hpa
  rw [hpa, pmfW.k_block_shape_proj_allowed.arm1] at h
  have hl0 : l.toNat ≠ 0 := fun e => hl (UInt64.toNat_inj.mp (by simpa using e))
  have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hl1 := L.toNat_sub_one_of_ne hl
  rcases h1 : pmfW n m pp (i + 1) (o + 1) (l - 1) with _ | ⟨r1, m1⟩
  · rw [h1] at h; simp [pmfW.k_proj_members_from] at h
  obtain ⟨hS1, hg1, hf1, hpl1⟩ := ih m m1 (i + 1) (o + 1) (l - 1) ms' r1 h1 hS hbs ⟨hms'.dec, Or.inr hms'.bound⟩
    (by rw [hi1, hl1]; omega)
  rw [hi1] at hpl1
  rw [h1] at h
  by_cases hb0 : b ≠ 0
  · rw [pmfW.k_proj_members_from.arm1 (hc1 := hb0)] at h
    have hpa' : bs.projAllowed i.toNat = true := by rw [← hb]; simpa using hb0
    have ho : o.toNat < iwTop m := by have := (hms.pslr hl).bound; omega
    rw [rdW_iw_grow hg1 ho] at h
    rcases h2 : consW n m1 (rdW (m.arr64 IW) o) (r1.headD 0) (r1.tail.headD 0) with _ | ⟨r2, m2⟩
    · rw [h2] at h; simp [pmfW.k_sl_cons] at h
    rw [h2, pmfW.k_sl_cons.arm1] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨hS2, hg2, hpl2, -⟩ := consW_pslr (fun q => decMS_mono q) h2 hS1 hpl1 (hx.grow (decMS_mono _) hg1)
    refine ⟨hS2, hg1.trans hg2, hf1.trans (consW_iwFrame h2), ?_⟩
    simpa [ConRon.Arena.projMembersFrom, hpa'] using hpl2
  · have hb0' : b = 0 := Classical.not_not.mp hb0
    rw [pmfW.k_proj_members_from.arm2 (hc1 := hb0')] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hpa' : bs.projAllowed i.toNat = false := by rw [← hb, hb0']; rfl
    refine ⟨hS1, hg1, hf1, ?_⟩
    simpa [ConRon.Arena.projMembersFrom, hpa'] using hpl1

/-- **`block_shape_proj_members` is `BlockShape.projMembers`**. -/
theorem bpmW_ok {vis : Word} {fe : IFEnv} {a : AState} {pp : Word} {bs : BlockShape} {n : Nat}
    {m m' : Mem} {r : List Word} (h : bpmW n m pp = some (r, m')) (hS : StageR vis fe m a)
    (hbs : DecB (fun m => decBS m pp.toNat) m bs) (hsl : ShapeSl m pp) :
    StageR vis fe m' a ∧ IWGrow m m' ∧ MemFrame [IW] [200] m m' ∧
      PSlR decMS bs.projMembers (r.headD 0) (r.tail.headD 0) m' := by
  obtain ⟨hmd, hmb, -, -⟩ := bsAt hbs hsl
  unfold bpmW at h
  rcases n with _ | n
  · cases h
  dsimp only at h
  rcases h1 : pmfW n m pp 0 (rdW (m.arr64 IW) pp) (rdW (m.arr64 IW) (pp + 1)) with _ | ⟨r1, m1⟩
  · rw [h1] at h; simp [bpmW.k_proj_members_from] at h
  rw [h1, bpmW.k_proj_members_from.arm1] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact pmfW_ok pp bs n m m1 0 _ _ bs.members r1 h1 hS hbs ⟨hmd, Or.inr hmb⟩
    (by simpa using (rdW (m.arr64 IW) (pp + 1)).toNat_lt)

/-- **`block_shape_proj_members` refines `BlockShape.projMembers`**: a fresh slice of member
records. -/
@[refines ConRon.Arena.BlockShape.projMembers]
theorem blockShapeProjMembers_refines (p : Prog) (hL : PmLook p) (n : Nat) (s₀ : St) {vis : Word}
    {fe : IFEnv} {a : AState} (pp : Word) (bs : BlockShape) (hS : StageR vis fe s₀.mem a)
    (hbs : DecB (fun m => decBS m pp.toNat) s₀.mem bs) (hsl : ShapeSl s₀.mem pp) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "block_shape_proj_members" [pp]
    ⦃fun r s' => LocEq s' s₀ ∧ StageR vis fe s'.mem a ∧ IWGrow s₀.mem s'.mem ∧
      MemFrame [IW] [200] s₀.mem s'.mem ∧
      PSlR decMS bs.projMembers (r.headD 0) (r.tail.headD 0) s'.mem; ⊤⦄ :=
  triple_post (bpmW_spec p hL n s₀ pp) fun _ _ ⟨hl, hm⟩ => ⟨hl, bpmW_ok hm hS hbs hsl⟩

/-- **`block_shape_proj_members`' contract** (`IndT/BlockC`'s `PmRefS`). -/
theorem pmRefS_of {G : Prop} {p : Prog} {dn : NIdx → Option ConLeche.Name} (hL : PmLook p)
    (hGnv : G → closedNV p _root_.L.Checker.nvFns = true) : PmRefS G p dn := by
  intro n vis fe env m a pp bs hB hq hsl
  rcases c : callE p n "block_shape_proj_members" [pp] m with e | ⟨r, m'⟩
  · exact fun hG => ErrClaim.of_callE_nv (hGnv hG) (_root_.L.Checker.nv_mem (by decide +kernel)) c
  obtain ⟨s', rfl, -, hS', hg, hfr, hpm⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (blockShapeProjMembers_refines p hL n _ pp bs hB.c.stage hq hsl) (callW_of_callE c)
  have hA' : AbsOK s'.mem := AFr.of_frame hfr (by decide) (by decide) hB.abs
  have hI' : IndMemos s'.mem := hB.ind.frame hfr (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact ⟨by decide, by decide, by decide⟩) (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; decide)
  exact ⟨(), a, rfl,
    ⟨⟨StageC.of_check hB.c hS' hA' hB.c.check (ConRon.Arena.Ext.refl _), hI', hA'⟩, hg,
      ⟨hB.c.check.state, ConRon.Arena.Ext.refl _, rfl⟩⟩, ⟨hpm.dec, Or.inr hpm.bound⟩⟩

end L.Ind

end
