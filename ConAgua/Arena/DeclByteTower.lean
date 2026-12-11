module

public import ConAgua.Arena.DeclByteGuard
public import ConAgua.Arena.WhnfProjRefine
public import ConAgua.Arena.LevelZero
import ConAgua.Arena.WhnfProjRefine2
import ConAgua.Arena.FormerNZRef
import ConAgua.Arena.ProjGuardRef
import ConAgua.Arena.IndPartsSpec.RecTW
import ConAgua.Arena.DeclNatLit
import ConAgua.Arena.PropReadRefine4
import ConAgua.Arena.CoreLevels
import ConAgua.Arena.InstLPLevel
import ConAgua.Arena.DefEqLeaves
import ConAgua.Arena.InferLeaves
import ConAgua.Arena.DefEqMid
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.Verdict
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.DeclArmsByte

@[expose] public section

/-!
# The byte array operations' projection towers under `CoreS` (lane `ronsync17`, helper `ronsync17-byte2`)

`app_of_const`, `struct_type_valued`, `field_body_ok`, `byte_field_ok`, `bit_vec_fin_ok`,
`byte_tower_ok`, `char_tower_ok`, `byte_op_tower_ok` (`DeclArmsByte.lean`), each a `CoreRef` of its
twin (con-ron's `Core.lean`, "The certified byte array operations"), at the view the gate pops back
to; their callees `find_proj` (`findProj_refines`), `former_res_sort` (`frsV_ok`) and
`lv_always_zero` (`lvAz_core`) are the core's.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena

open L.Ind

/-- The lookups of the towers' proofs. -/
structure ByteTowerProg (p : Prog) : Prop extends ByteGuardProg p where
  proj : ProjProg p
  lAppOfConst : p.lookup "app_of_const" = some appOfConstL
  lStructTypeValued : p.lookup "struct_type_valued" = some structTypeValuedL
  lFieldBodyOk : p.lookup "field_body_ok" = some fieldBodyOkL
  lByteFieldOk : p.lookup "byte_field_ok" = some byteFieldOkL
  lBitVecFinOk : p.lookup "bit_vec_fin_ok" = some bitVecFinOkL
  lByteTowerOk : p.lookup "byte_tower_ok" = some byteTowerOkL
  lCharTowerOk : p.lookup "char_tower_ok" = some charTowerOkL
  lByteOpTowerOk : p.lookup "byte_op_tower_ok" = some byteOpTowerOkL
  lFormerResSort : p.lookup "former_res_sort" = some formerResSortL
  lPiResult : p.lookup "pi_result" = some piResultL
  lLvAlwaysZero : p.lookup "lv_always_zero" = some lvAlwaysZero
  lLvNode : p.lookup "lv_node" = some lvNode
  lLhPush : p.lookup "lh_push" = some lhPush
  lLvZero : p.lookup "lv_zero" = some lvZero

/-- The `FieldBody` `(kind, n)` stands for: `kind 0` `appOf n`, any other `isConst n`
(`field_body_ok`'s test). -/
def decFB (kind n : Word) : FieldBody :=
  if kind = 0 then .appOf (decI n) else .isConst (decI n)

l_model appOfConst_specW (p : Prog) (hp : p.lookup "app_of_const" = some appOfConstL)
  fns [hp ↦ appOfConstW list]
  specs [callW_spec p n "pin_word"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  bind ntBW

l_model structTypeValued_specW (p : Prog) (hp : p.lookup "struct_type_valued" = some structTypeValuedL)
  fns [hp ↦ structTypeValuedW list]
  specs [callW_spec p n "env_find", callW_spec p n "former_res_sort", callW_spec p n "lv_always_zero"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  bind ntBW

l_model fieldBodyOk_specW (p : Prog) (hp : p.lookup "field_body_ok" = some fieldBodyOkL)
  fns [hp ↦ fieldBodyOkW list]
  specs [callW_spec p n "app_of_const", callW_spec p n "const_e"]
  grind [arena_grind] bind ntBW

l_model byteFieldOk_specW (p : Prog) (hp : p.lookup "byte_field_ok" = some byteFieldOkL)
  fns [hp ↦ byteFieldOkW list]
  specs [callW_spec p n "find_proj", callW_spec p n "field_body_ok", callW_spec p n "struct_type_valued"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  bind ntBW

l_model bitVecFinOk_specW (p : Prog) (hp : p.lookup "bit_vec_fin_ok" = some bitVecFinOkL)
  fns [hp ↦ bitVecFinOkW list]
  specs [callW_spec p n "pin_at", callW_spec p n "byte_field_ok"]
  grind [arena_grind] bind ntBW

l_model byteTowerOk_specW (p : Prog) (hp : p.lookup "byte_tower_ok" = some byteTowerOkL)
  fns [hp ↦ byteTowerOkW list]
  specs [callW_spec p n "pin_at", callW_spec p n "byte_field_ok", callW_spec p n "bit_vec_fin_ok"]
  grind [arena_grind] bind ntBW

l_model charTowerOk_specW (p : Prog) (hp : p.lookup "char_tower_ok" = some charTowerOkL)
  fns [hp ↦ charTowerOkW list]
  specs [callW_spec p n "pin_at", callW_spec p n "byte_field_ok", callW_spec p n "bit_vec_fin_ok"]
  grind [arena_grind] bind ntBW

l_model byteOpTowerOk_specW (p : Prog) (hp : p.lookup "byte_op_tower_ok" = some byteOpTowerOkL)
  fns [hp ↦ byteOpTowerOkW list]
  specs [callW_spec p n "pin_at", callW_spec p n "byte_tower_ok"]
  grind [arena_grind] bind ntBW

private theorem viewApp_runB {a : AState} {h : EIdx} :
    (viewApp h).run a = .ok (a.store.viewApp h, a) := by
  simp [viewApp, StateT.run_get]; rfl

private theorem viewConst_runB {a : AState} {h : EIdx} :
    (viewConst h).run a = .ok (a.store.viewConst h, a) := by
  simp [viewConst, StateT.run_get]; rfl

theorem decFB_zero (n : Word) : decFB 0 n = .appOf (decI n) := rfl
theorem decFB_one (n : Word) : decFB 1 n = .isConst (decI n) := rfl

/-- A pin read writes nothing and answers a handle. -/
theorem pin_mem {p : Prog} (hL : StrLitProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name}
    {m m' : Mem} {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb i : Word} {r : List Word}
    (hS : CoreS dn m a vis fe M eb) (h : callW p n "pin_at" [i] m = some (r, m')) :
    m' = m ∧ HW (r.headD 0) := by
  obtain ⟨s', rfl, hm, -, hpw, -⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hL.pinAt n _ a ⟨fun _ => hS.pins⟩ i) h
  exact ⟨hm, hpw⟩

section calls
variable {p : Prog} (hp : ByteTowerProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

/-- **`app_of_const` refines `appOfConst`.** -/
@[refines ConRon.Arena.appOfConst]
theorem appOfConst_call (hS : CoreS dn m a vis fe M eb) {nw e : Word} (hn : HW nw) (he : HW e)
    (h : callW p n "app_of_const" [nw, e] m = some (r, m')) :
    CoreRef (appOfConst (decI nw) (decE e)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (appOfConst_specW p hp.lAppOfConst (n + 1) _ nw e) h
  change appOfConstW p (n + 1) m nw e = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  rw [appOfConstW.eq_2] at hW
  have hR := hS.arena.base
  unfold appOfConst
  rw [decE_tag_app_beq e he]
  by_cases t4 : tagW e = 4
  case neg =>
    rw [ite_eq_left t4, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    simp only [t4, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact coreRef_ret hS rfl (by unfold ResH HW; decide)
  rw [ite_eq_right (fun x => x t4)] at hW
  simp only [t4, decide_true, ↓reduceIte]
  by_cases v1 : tierW e ≠ 0 ∧ rdW (m.arr64 ↑CTL) 1 = 0
  · rw [ite_eq_left v1] at hW; cases hW
  rw [ite_eq_right v1] at hW
  by_cases v2 : tcnt m APP (tierW e) ≤ idxA e
  · rw [ite_eq_left v2] at hW; cases hW
  rw [ite_eq_right v2] at hW
  have hvA : viewOKA m e := ⟨v1, UInt64.not_le.mp v2⟩
  obtain ⟨-, hf, -⟩ := view_app m a hR e he hvA t4
  generalize hfw : tfld m APP (tierW e) (idxA e) 0 = f at hW hf
  have hva := viewApp_ok m a hR e he hvA
  rw [hfw] at hva
  refine coreRef_congr (T' := if ((decE f).tag == ETag.const) = true then
      (do match ← viewConst (decE f) with
        | none => failDanglingE
        | some (h, us) => do
          let el ← emptyLevels
          pure (us == el && h == decI nw)) else pure false) ?_ ?_
  · simp only [StateT.run_bind, viewApp_runB, hva, except_ok_bind]; rfl
  rw [decE_tag_const_beq f hf]
  by_cases t3 : tagW f = 3
  case neg =>
    rw [ite_eq_left t3, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    simp only [t3, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact coreRef_ret hS rfl (by unfold ResH HW; decide)
  rw [ite_eq_right (fun x => x t3)] at hW
  simp only [t3, decide_true, ↓reduceIte]
  by_cases w1 : tierW f ≠ 0 ∧ rdW (m.arr64 ↑CTL) 1 = 0
  · rw [ite_eq_left w1] at hW; cases hW
  rw [ite_eq_right w1] at hW
  by_cases w2 : tcnt m CONST (tierW f) ≤ idxW f
  · rw [ite_eq_left w2] at hW; cases hW
  rw [ite_eq_right w2] at hW
  have hvC : viewOK m f CONST := ⟨w1, UInt64.not_le.mp w2⟩
  have hvc := viewConst_ok m a hR f hf hvC
  obtain ⟨-, -, -, -, -, hn0, hu0⟩ := view_const_words m a hR f hf hvC t3
  rcases h1 : callW p n "pin_word" [52] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  obtain ⟨e1, -, hr1⟩ := callW_pinWord p hp.toStrLitProg.pinWord n m 52 r₁ m₁ h1
  subst m₁
  refine coreRef_congr (T' := (pure ((decI (tfld m CONST (tierW f) (idxW f) 1) : LsIdx) ==
      decI (pinW m 52) && (decI (tfld m CONST (tierW f) (idxW f) 0) : NIdx) == decI nw) : AM Bool))
    ?_ ?_
  · simp only [StateT.run_bind, viewConst_runB, hvc, except_ok_bind, emptyLevels,
      pinEmptyLevels_run hS.pins]
  refine coreRef_ret hS ?_ ?_
  · rw [decI_beq _ _ hu0 hS.pins.lv_lt.1, decI_beq _ _ hn0 hn, hr1]
    unfold decBool
    simp only [List.headD_cons, show ((52 : Word).toNat) = 52 from rfl]
    by_cases x1 : tfld m CONST (tierW f) (idxW f) 1 = pinW m 52 <;>
      by_cases x2 : tfld m CONST (tierW f) (idxW f) 0 = nw <;> simp [x1, x2]
  · unfold ResH HW; split <;> split <;> decide

/-- **`struct_type_valued` refines `structTypeValued`.** -/
@[refines ConRon.Arena.structTypeValued]
theorem structTypeValued_call (hS : CoreS dn m a vis fe M eb) {t : Word} (ht : HW t)
    (h : callW p n "struct_type_valued" [vis, t] m = some (r, m')) :
    CoreRef (structTypeValued fe (decI t)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (structTypeValued_specW p hp.lStructTypeValued (n + 1) _ vis t) h
  change structTypeValuedW p (n + 1) m vis t = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  rw [structTypeValuedW.eq_2] at hW
  have hR := hS.arena.base
  rcases h1 : callW p n "env_find" [t, vis] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨e1, hfind, hdec⟩ := callW_envFind p hp.toStrLitProg.toWhnfDeltaProg' n
    ⟨m, Locals.init []⟩ vis t hS.env ht r₁ m₁ h1
  subst m₁
  simp only [erRd_foldN] at hW
  unfold structTypeValued
  by_cases f0 : r₁.headD 0 = 0
  · rw [ite_eq_left f0, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    rw [hfind, envFound, ite_eq_left f0]
    exact coreRef_ret hS rfl (by unfold ResH HW; decide)
  rw [ite_eq_right f0] at hW
  obtain ⟨ci, hci⟩ := hdec f0
  have hfd : fe.find? (decI t) = some ci := by rw [hfind, envFound, ite_eq_right f0]; exact hci
  rw [hfd]
  have htag := tagWord hci
  cases ci with
  | indInfo cvt caps =>
    have hk3 : erRd m (r₁.tail.headD 0) = 3 := UInt64.toNat_inj.mp (by rw [htag]; rfl)
    simp only [hk3, ne_eq, not_true_eq_false, ↓reduceIte] at hW
    obtain ⟨wt, -, hwt, hlt, hty, -⟩ := natCvWords (decCI_indInfo_iff.mp hci).2.1
    rw [hwt] at hW
    rcases h2 : callW p n "former_res_sort" [wt] m with _ | ⟨r₂, m₂⟩
    · rw [h2] at hW; cases hW
    rw [h2, bW_some] at hW
    obtain ⟨s2, rfl, -, hW2⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (frsV_spec p hp.lFormerResSort n ⟨m, Locals.init []⟩ _) h2
    obtain ⟨hm2, hrun2, hok2, hsv2⟩ := frsV_ok hp.lPiResult hR hlt hW2
    rw [hm2] at hW
    have hrun2' : (formerResSort cvt.type).run a = .ok (decOS r₂, a) := by
      rw [hty, ← decE_eq]; exact hrun2
    refine coreRef_congr (T' := (match decOS r₂ with
      | some s => do let l ← readLevelM s; pure (!l.isAlwaysZero)
      | none => pure false : AM Bool)) ?_ ?_
    · simp only [StateT.run_bind, hrun2', except_ok_bind]; rfl
    by_cases g0 : r₂.headD 0 = 0
    · rw [ite_eq_left g0, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, rfl⟩ := hW
      simp only [decOS, g0, ↓reduceIte]
      exact coreRef_ret hS rfl (show ResH [0] by unfold ResH HW; decide)
    rw [ite_eq_right g0] at hW
    simp only [decOS, g0, ↓reduceIte]
    obtain ⟨_, hv⟩ := hsv2 g0
    obtain ⟨l, hdl⟩ := hS.den.sort _ _ hv
    obtain ⟨X, hX, hXok⟩ := readLevelM_run' _ _ l hdl hS.readL
    have hS5 := hS.withReadLC X hXok
    have hu : HW (r₂.tail.headD 0) := hok2 g0
    rcases h3 : callW p n "lv_always_zero" [r₂.tail.headD 0] m with _ | ⟨r₃, m₃⟩
    · rw [h3] at hW; cases hW
    rw [h3, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    obtain ⟨s3, hs3, -, hW3⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (lvAzW_spec p hp.lLvAlwaysZero n ⟨m, Locals.init []⟩ _) h3
    rw [hs3] at hW3
    obtain ⟨hw3, hS6, hK6⟩ := lvAz_core hp.lLvNode hp.lLhPush hp.lLvZero hS5 hu hdl hW3
    refine cref_run (by simp only [StateT.run_bind, hX, except_ok_bind]; rfl)
      ⟨M, hS6, KeptAll.refl _ _, hK6⟩ ?_ ?_
    · unfold decBool; rw [hw3]; by_cases hz : l.isAlwaysZero <;> simp [hz]
    · unfold ResH HW; split <;> decide
  | _ =>
    have hk3 : erRd m (r₁.tail.headD 0) ≠ 3 := fun e => by rw [e] at htag; cases htag
    simp only [hk3, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact coreRef_ret hS rfl (by unfold ResH HW; decide)

/-- **`field_body_ok` refines `fieldBodyOk`.** -/
@[refines ConRon.Arena.fieldBodyOk]
theorem fieldBodyOk_call (hS : CoreS dn m a vis fe M eb) {kind nw e : Word} (hn : HW nw)
    (he : HW e) (h : callW p n "field_body_ok" [kind, nw, e] m = some (r, m')) :
    CoreRef (fieldBodyOk (decFB kind nw) (decE e)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (fieldBodyOk_specW p hp.lFieldBodyOk (n + 1) _ kind nw e) h
  change fieldBodyOkW p (n + 1) m kind nw e = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  rw [fieldBodyOkW.eq_2] at hW
  unfold decFB
  by_cases hk : kind = 0
  · rw [ite_eq_left hk] at hW
    simp only [hk, ↓reduceIte, fieldBodyOk]
    exact call_last hW fun _ _ h2 => appOfConst_call hp hS hn he h2
  rw [ite_eq_right hk] at hW
  simp only [hk, ↓reduceIte, fieldBodyOk]
  rcases h2 : callW p n "const_e" [nw] m with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  have hC := constE_call p hp.toStrLitProg hS hn h2
  refine coreRef_bind hC fun M₂ hS₂ => coreRef_ret hS₂ ?_ ?_
  · have hr2 : HW (r₂.headD 0) := hC.resOk
    show (decE e == decE (r₂.headD 0)) = _
    simp only [decE_eq]
    rw [decI_beq _ _ he hr2]
    unfold decBool
    simp only [List.headD_cons]
    generalize r₂.headD 0 = w
    by_cases e2 : e = w <;> simp [e2]
  · unfold ResH HW; split <;> decide

/-- **`byte_field_ok` refines `byteFieldOk`.** -/
@[refines ConRon.Arena.byteFieldOk]
theorem byteFieldOk_call (hS : CoreS dn m a vis fe M eb) {t np kind nw : Word} (ht : HW t)
    (hn : HW nw) (h : callW p n "byte_field_ok" [vis, t, np, kind, nw] m = some (r, m')) :
    CoreRef (byteFieldOk fe (decI t) np.toNat (decFB kind nw)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteFieldOk_specW p hp.lByteFieldOk (n + 1) _ vis t np kind nw) h
  change byteFieldOkW p (n + 1) m vis t np kind nw = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  rw [byteFieldOkW.eq_2] at hW
  simp only [erRd_foldN] at hW
  rcases h1 : callW p n "find_proj" [vis, t, 0] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  cases n with
  | zero => rw [callW_zero] at h1; cases h1
  | succ n =>
  obtain ⟨s1, rfl, -, hW1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (findProj_spec p hp.proj n _ vis t 0) h1
  obtain ⟨hm1, -, hfp, hfs⟩ := findProj_word p hp.proj n ⟨m, Locals.init []⟩ vis t 0 hS.env hS.erec hW1
  simp only at hm1
  rw [hm1] at hW
  unfold byteFieldOk
  rw [show (0 : Nat) = (0 : Word).toNat from rfl, hfp]
  by_cases f0 : r₁.headD 0 = 0
  · rw [ite_eq_left f0, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    simp only [decEntry, f0, ↓reduceIte]
    exact coreRef_ret hS rfl (show ResH [0] by unfold ResH HW; decide)
  rw [ite_eq_right f0] at hW
  obtain ⟨tbl, htbl, -⟩ := hfs f0
  have hde : decEntry (erecP m) (r₁.headD 0) (r₁.tail.headD 0) (0 : Word).toNat =
      some (tbl.entry 0) := by simp only [decEntry, f0, ↓reduceIte, htbl]; rfl
  rw [hde]
  obtain ⟨hlen, hnp, -⟩ := decTbl_words (erRdOK m) htbl
  generalize r₁.tail.headD 0 = q at hW htbl hlen hnp
  by_cases c1 : erRd m (q + ProjTbl.numParams) = np
  case neg =>
    simp only [c1, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have : ((tbl.entry 0).numParams == np.toNat) = false := by
      simp only [IProjTable.entry, hnp, beq_eq_false_iff_ne, ne_eq]
      exact fun e => c1 (UInt64.toNat_inj.mp e)
    simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact coreRef_ret hS rfl (show ResH [0] by unfold ResH HW; decide)
  simp only [c1, ne_eq, not_true_eq_false, ↓reduceIte] at hW
  by_cases c2 : erRd m (q + ProjTbl.lpsLen) = 0
  case neg =>
    simp only [c2, not_false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have : (tbl.entry 0).levelParams.isEmpty = false := by
      simp only [IProjTable.entry, List.isEmpty_eq_false_iff, ne_eq]
      intro e; apply c2; rw [e] at hlen; exact UInt64.toNat_inj.mp (by simpa using hlen.symm)
    simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact coreRef_ret hS rfl (show ResH [0] by unfold ResH HW; decide)
  simp only [c2, not_true_eq_false, ↓reduceIte] at hW
  have hc : ((tbl.entry 0).numParams == np.toNat && (tbl.entry 0).levelParams.isEmpty) = true := by
    simp only [IProjTable.entry, hnp, c1, beq_self_eq_true, Bool.true_and, List.isEmpty_iff]
    rw [← List.length_eq_zero_iff, hlen, c2]; rfl
  simp only [hc, ↓reduceIte]
  obtain ⟨hbw, hbd⟩ := decTbl_body (erRdOK m) htbl 0
  simp only [UInt64.add_zero] at hbw hbd
  generalize hb : (if 0 < erRd m (q + ProjTbl.bodiesLen) then
    erRd m (erRd m (q + ProjTbl.bodiesOff)) else 0) = bw at hbw hbd
  have hW' : byteFieldOkW.j1 p (n + 1) vis t kind nw bw m = some (r, m') := by
    rw [← hb]; split <;> simp_all
  rw [show (tbl.entry 0).body = decE bw from hbd.symm]
  rw [byteFieldOkW.j1] at hW'
  rcases h2 : callW p (n + 1) "field_body_ok" [kind, nw, bw] m with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW'; cases hW'
  rw [h2, bW_some] at hW'
  refine coreRef_bind (fieldBodyOk_call hp hS hn hbw h2) fun M₂ hS₂ => and_step hS₂ hW' fun hW₃ => ?_
  exact call_last hW₃ fun _ _ h3 => structTypeValued_call hp hS₂ ht h3

/-- **`bit_vec_fin_ok` refines `bitVecFinOk`.** -/
@[refines ConRon.Arena.bitVecFinOk]
theorem bitVecFinOk_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "bit_vec_fin_ok" [vis] m = some (r, m')) :
    CoreRef (bitVecFinOk fe) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (bitVecFinOk_specW p hp.lBitVecFinOk (n + 1) _ vis) h
  change bitVecFinOkW p (n + 1) m vis = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [bitVecFinOkW.eq_2] at hW
  unfold bitVecFinOk pinBitVec pinFin pinNat
  rcases h1 : callW p n "pin_at" [61] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨e1, hw1⟩ := pin_mem hL hS h1
  subst m₁
  refine pin_stepAny p hL hS h1 ?_
  rcases h2 : callW p n "pin_at" [62] m with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  obtain ⟨e2, hw2⟩ := pin_mem hL hS h2
  subst m₂
  refine pin_stepAny p hL hS h2 ?_
  rcases h3 : callW p n "byte_field_ok" [vis, r₁.headD 0, 1, 0, r₂.headD 0] m with _ | ⟨r₃, m₃⟩
  · rw [h3] at hW; cases hW
  rw [h3, bW_some] at hW
  have hB := byteFieldOk_call hp hS hw1 hw2 h3
  rw [decFB_zero] at hB
  refine coreRef_bind hB fun M₃ hS₃ => and_step hS₃ hW fun hW₄ => ?_
  rcases h4 : callW p n "pin_at" [1] m₃ with _ | ⟨r₄, m₄⟩
  · rw [h4] at hW₄; cases hW₄
  rw [h4, bW_some] at hW₄
  obtain ⟨e4, hw4⟩ := pin_mem hL hS₃ h4
  subst m₄
  refine pin_stepAny p hL hS₃ h4 ?_
  refine call_last hW₄ fun _ _ h5 => ?_
  have hB2 := byteFieldOk_call hp hS₃ hw2 hw4 h5
  rwa [decFB_one] at hB2

/-- **`byte_tower_ok` refines `byteTowerOk`.** -/
@[refines ConRon.Arena.byteTowerOk]
theorem byteTowerOk_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "byte_tower_ok" [vis] m = some (r, m')) :
    CoreRef (byteTowerOk fe) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteTowerOk_specW p hp.lByteTowerOk (n + 1) _ vis) h
  change byteTowerOkW p (n + 1) m vis = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [byteTowerOkW.eq_2] at hW
  unfold byteTowerOk pinUInt8 pinBitVec
  rcases h1 : callW p n "pin_at" [59] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨e1, hw1⟩ := pin_mem hL hS h1
  subst m₁
  refine pin_stepAny p hL hS h1 ?_
  rcases h2 : callW p n "pin_at" [61] m with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  obtain ⟨e2, hw2⟩ := pin_mem hL hS h2
  subst m₂
  refine pin_stepAny p hL hS h2 ?_
  rcases h3 : callW p n "byte_field_ok" [vis, r₁.headD 0, 0, 0, r₂.headD 0] m with _ | ⟨r₃, m₃⟩
  · rw [h3] at hW; cases hW
  rw [h3, bW_some] at hW
  have hB := byteFieldOk_call hp hS hw1 hw2 h3
  rw [decFB_zero] at hB
  refine coreRef_bind hB fun M₃ hS₃ => and_step hS₃ hW fun hW₄ => ?_
  exact call_last hW₄ fun _ _ h5 => bitVecFinOk_call hp hS₃ h5

/-- **`char_tower_ok` refines `charTowerOk`.** -/
@[refines ConRon.Arena.charTowerOk]
theorem charTowerOk_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "char_tower_ok" [vis] m = some (r, m')) :
    CoreRef (charTowerOk fe) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (charTowerOk_specW p hp.lCharTowerOk (n + 1) _ vis) h
  change charTowerOkW p (n + 1) m vis = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [charTowerOkW.eq_2] at hW
  unfold charTowerOk pinChar pinUInt32 pinBitVec
  rcases h1 : callW p n "pin_at" [10] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨e1, hw1⟩ := pin_mem hL hS h1
  subst m₁
  refine pin_stepAny p hL hS h1 ?_
  rcases h2 : callW p n "pin_at" [63] m with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  obtain ⟨e2, hw2⟩ := pin_mem hL hS h2
  subst m₂
  refine pin_stepAny p hL hS h2 ?_
  rcases h3 : callW p n "byte_field_ok" [vis, r₁.headD 0, 0, 1, r₂.headD 0] m with _ | ⟨r₃, m₃⟩
  · rw [h3] at hW; cases hW
  rw [h3, bW_some] at hW
  have hB := byteFieldOk_call hp hS hw1 hw2 h3
  rw [decFB_one] at hB
  refine coreRef_bind hB fun M₃ hS₃ => and_step hS₃ hW fun hW₄ => ?_
  rcases h4 : callW p n "pin_at" [61] m₃ with _ | ⟨r₄, m₄⟩
  · rw [h4] at hW₄; cases hW₄
  rw [h4, bW_some] at hW₄
  obtain ⟨e4, hw4⟩ := pin_mem hL hS₃ h4
  subst m₄
  refine pin_stepAny p hL hS₃ h4 ?_
  rcases h5 : callW p n "byte_field_ok" [vis, r₂.headD 0, 0, 0, r₄.headD 0] m₃ with _ | ⟨r₅, m₅⟩
  · rw [h5] at hW₄; cases hW₄
  rw [h5, bW_some] at hW₄
  have hB2 := byteFieldOk_call hp hS₃ hw2 hw4 h5
  rw [decFB_zero] at hB2
  refine coreRef_bind hB2 fun M₅ hS₅ => and_step hS₅ hW₄ fun hW₆ => ?_
  exact call_last hW₆ fun _ _ h6 => bitVecFinOk_call hp hS₅ h6

/-- **`byte_op_tower_ok` refines `byteOpTowerOk`.** -/
@[refines ConRon.Arena.byteOpTowerOk]
theorem byteOpTowerOk_call (hS : CoreS dn m a vis fe M eb) {c : Word} (hc : HW c)
    (h : callW p n "byte_op_tower_ok" [vis, c] m = some (r, m')) :
    CoreRef (byteOpTowerOk fe (decI c)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteOpTowerOk_specW p hp.lByteOpTowerOk (n + 1) _ vis c) h
  change byteOpTowerOkW p (n + 1) m vis c = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [byteOpTowerOkW.eq_2] at hW
  unfold byteOpTowerOk pinByteArraySize
  rcases h1 : callW p n "pin_at" [64] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨e1, hw1⟩ := pin_mem hL hS h1
  subst m₁
  refine pin_stepAny p hL hS h1 ?_
  rw [decI_beq _ _ hc hw1]
  by_cases e : c = r₁.headD 0
  · rw [ite_eq_left e, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    simp only [e, decide_true, ↓reduceIte]
    exact coreRef_ret hS rfl (by unfold ResH HW; decide)
  · rw [ite_eq_right e] at hW
    simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact call_last hW fun _ _ h2 => byteTowerOk_call hp hS h2

end calls

end L.Arena
