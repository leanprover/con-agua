module

public import ConAgua.Arena.DeclStrStmts
public import ConAgua.Arena.DeclDivModSpec.PureRun
import ConAgua.Arena.DeclByteEqs
import ConAgua.Arena.DeclDivModSpec.Cons
import ConAgua.Arena.DeclDivModSpec.BoolCtorTyped
import ConAgua.Arena.DeclDivModSpec.CertTwoEqs
import ConAgua.Arena.IndCopy2
import ConAgua.Arena.IndInstallSpec.DomsW
import ConAgua.Arena.IndPartsSpec.MemberNames
import ConAgua.Arena.LitProjOfList
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Census.Attr
import ConRon.Bridge.Pers
import all ConAgua.Arena.DeclArmsStr

@[expose] public section

/-!
# The `String.ofList`/`Char.ofNat` certificates' statements under `StageR` (lane `ronsync17`,
helper `ronsync17-oflist2`)

The builders of `DeclArmsStr.lean` ("The old string-literal rule's certificates"), each a
`CallRef` of its twin (con-ron's `DeclCheck.lean`, task #662), in the pattern of `DeclStrStmts.lean`:
the straight-line builders by `Sim.ntB` chains over their callees' refinements; the statements as
`StmtL` slices of `rec3` records `[hyps.off, hyps.len, concl]` (`DeclDivModSpec/PureRun.lean`).
The gate past the reads (`DeclOfListAt.lean`) reads `ofListBytesEq_ref` and
`ofListCertStmtsAt_ref`.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- The lookups of the statements' builders. -/
structure OfListStmtsProg (p : Prog) : Prop extends StrStmtsProg p where
  lOfBA : p.lookup "of_ba" = some ofBAL
  lEqStr : p.lookup "eq_str" = some eqStrL
  lOfListCtxRest : p.lookup "of_list_ctx_rest" = some ofListCtxRest
  lOfListCtx : p.lookup "of_list_ctx" = some ofListCtxL
  lOfListStepTys : p.lookup "of_list_step_tys" = some ofListStepTys
  lOfListStep : p.lookup "of_list_step" = some ofListStepL
  lOfListStepsGo : p.lookup "of_list_steps_go" = some ofListStepsGoL
  lOfListSteps : p.lookup "of_list_steps" = some ofListStepsL
  lOfListCertStmts : p.lookup "of_list_cert_stmts" = some ofListCertStmtsL
  lCharOfNatCertStmts : p.lookup "char_of_nat_cert_stmts" = some charOfNatCertStmtsL
  lOfListCertStmtsAt : p.lookup "of_list_cert_stmts_at" = some ofListCertStmtsAtL
  lOfListBytesEq : p.lookup "of_list_bytes_eq" = some ofListBytesEqL
  lListCharTy : p.lookup "list_char_ty" = some listCharTyL

/-- A pair of handle words `(r[0], r[1])`. -/
def decW2E (_m : Mem) (r : List Word) (x : EIdx × EIdx) : Prop :=
  H (r.headD 0) ∧ H (r.tail.headD 0) ∧ decI (r.headD 0) = x.1 ∧ decI (r.tail.headD 0) = x.2


/-! ## The models (generated) -/

l_model ofBA_specW (p : Prog) (hp : p.lookup "of_ba" = some ofBAL)
  fns [hp ↦ ofBAW list]
  specs [callW_spec p n "pin_at", callW_spec p n "byte_array_of_list", callW_spec p n "nat_ap2"]
  grind [arena_grind] bind ntBW

l_model eqStr_specW (p : Prog) (hp : p.lookup "eq_str" = some eqStrL)
  fns [hp ↦ eqStrW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "eq_at1"]
  grind [arena_grind] bind ntBW

l_model ofListBytesEq_specW (p : Prog) (hp : p.lookup "of_list_bytes_eq" = some ofListBytesEqL)
  fns [hp ↦ ofListBytesEqW list]
  specs [callW_spec p n "list_char_ty", callW_spec p n "intern_fvar", callW_spec p n "mk_app",
    callW_spec p n "pin_at", callW_spec p n "mk_proj", callW_spec p n "nat_ap1"]
  grind [arena_grind] bind ntBW

l_model ofListCtxRest_specW (p : Prog) (hp : p.lookup "of_list_ctx_rest" = some ofListCtxRest)
  fns [hp ↦ ofListCtxRestW list]
  specs [callW_spec p n "intern_fvar", callW_spec p n "mk_app", callW_spec p n "of_ba",
    callW_spec p n "eq_str"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListCtx_specW (p : Prog) (hp : p.lookup "of_list_ctx" = some ofListCtxL)
  fns [hp ↦ ofListCtxW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "intern_fvar",
    callW_spec p n "char_code", callW_spec p n "list_char_ty", callW_spec p n "list_u8_ty",
    callW_spec p n "cert_utf8_valid", callW_spec p n "iw_alloc", callW_spec p n "of_list_ctx_rest"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListStepTys_specW (p : Prog) (hp : p.lookup "of_list_step_tys" = some ofListStepTys)
  fns [hp ↦ ofListStepTysW list]
  specs [callW_spec p n "iw_alloc"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListStep_specW (p : Prog) (hp : p.lookup "of_list_step" = some ofListStepL)
  fns [hp ↦ ofListStepW list]
  specs [callW_spec p n "bytes_onto", callW_spec p n "cert_utf8_valid", callW_spec p n "intern_fvar",
    callW_spec p n "of_ba", callW_spec p n "pin_at", callW_spec p n "const_e_zero",
    callW_spec p n "mk_app", callW_spec p n "eq_str", callW_spec p n "of_list_step_tys",
    callW_spec p n "rec3"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListStepsGo_specW (p : Prog) (hp : p.lookup "of_list_steps_go" = some ofListStepsGoL)
  fns [hp ↦ ofListStepsGoW list]
  specs [callW_spec p n "of_list_step", callW_spec p n "of_list_steps_go"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListSteps_specW (p : Prog) (hp : p.lookup "of_list_steps" = some ofListStepsL)
  fns [hp ↦ ofListStepsW list]
  specs [callW_spec p n "utf8_ranges", callW_spec p n "of_list_steps_go"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListCertStmts_specW (p : Prog) (hp : p.lookup "of_list_cert_stmts" = some ofListCertStmtsL)
  fns [hp ↦ ofListCertStmtsW list]
  specs [callW_spec p n "of_list_ctx", callW_spec p n "byte_list_nil", callW_spec p n "cert_utf8_valid",
    callW_spec p n "intern_fvar", callW_spec p n "of_ba", callW_spec p n "pin_at",
    callW_spec p n "const_e_zero", callW_spec p n "mk_app", callW_spec p n "eq_str",
    callW_spec p n "sl_new1", callW_spec p n "rec3", callW_spec p n "iw_alloc",
    callW_spec p n "of_list_steps"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model charOfNatCertStmts_specW (p : Prog)
  (hp : p.lookup "char_of_nat_cert_stmts" = some charOfNatCertStmtsL)
  fns [hp ↦ charOfNatCertStmtsW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "intern_fvar",
    callW_spec p n "mk_app", callW_spec p n "char_code", callW_spec p n "eq_at1",
    callW_spec p n "utf8_leq", callW_spec p n "utf8_geq", callW_spec p n "iw_alloc",
    callW_spec p n "rec3"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListCertStmtsAt_specW (p : Prog)
  (hp : p.lookup "of_list_cert_stmts_at" = some ofListCertStmtsAtL)
  fns [hp ↦ ofListCertStmtsAtW list]
  specs [callW_spec p n "pin_at", callW_spec p n "of_list_cert_stmts",
    callW_spec p n "char_of_nat_cert_stmts"]
  grind [arena_grind] bind ntBW

section stmts
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- **`list_char_ty()` refines `listCharTy`** at the stage relation: `List.{0} Char`. -/
@[refines ConRon.Arena.listCharTy]
theorem listCharTy_ref (hX : OfListStmtsProg p) :
    CallRef p "list_char_ty" [] (StageR vis fe) listCharTy (KeepPost vis fe decW0E) := by
  intro n m a r m' hS h
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', hs', -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (listCharTy_spec p hX.lListCharTy n _) h
  have hM := hX.toMasterProg
  have hsim : Sim (lctW p n m) listCharTy a
      (fun w x m' a' => StageR vis fe m' a' ∧ IWGrow m m' ∧ H w ∧ decI w = x) := by
    unfold lctW listCharTy
    refine Sim.ntB ((pinSlot_ref p hM.lPinAt 7 pinList rfl).simG hS (.refl m))
      fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
    refine Sim.ntB ((constEZero_ref hX.toByteBaseProg (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
      fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
    refine Sim.ntB ((pinSlot_ref p hM.lPinAt 10 pinChar rfl).simG hS2 hg2)
      fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
    refine Sim.ntB ((constE_ref hM (r3.headD 0)).simG ⟨hS3, hl3⟩ hg3)
      fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
    exact Sim.ntRet ((mkApp_ref hM (r2.headD 0) (r4.headD 0)).simG hS4 hg4) fun _ _ _ _ _ h => h
  obtain ⟨x, a', hr, hS', hg', hw, hx⟩ := hsim _ _ hW
  subst hs'
  exact ⟨x, a', hr, hS', hg', hw, hx⟩

/-- **`of_ba(bs, h)` refines `ofBA`**: `String.ofByteArray ⟨⟨bs⟩⟩ h`. -/
@[refines ConRon.Arena.ofBA]
theorem ofBA_ref (hX : OfListStmtsProg p) (bs h : Word) :
    CallRef p "of_ba" [bs, h] (fun m s => StageR vis fe m s ∧ H h) (ofBA (decE bs) (decE h))
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => ofBAW p (j + 1) mm bs h)
    (fun j s₀ => ofBA_specW p hX.lOfBA (j + 1) s₀ bs h) fun j m s ⟨hS, hh⟩ => ?_
  rw [ofBAW.arm1]; unfold ofBA
  refine Sim.ntB ((pinSlot_ref p hX.lPinAt 52 pinStringOfByteArray rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((byteArrayOfList_ref hX.toByteBaseProg bs).simG hS1 hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  exact Sim.ntRet ((natAp2_ref hX.toNatEqProg (r1.headD 0) (r2.headD 0) h).simG
    ⟨hS2, hl1, hl2, hh⟩ hg2) fun _ _ _ _ _ h => h

/-- **`eq_str(a, b)` refines `eqStr`**: `Eq.{1} String a b`. -/
@[refines ConRon.Arena.eqStr]
theorem eqStr_ref (hX : OfListStmtsProg p) (x y : Word) :
    CallRef p "eq_str" [x, y] (StageR vis fe) (eqStr (decE x) (decE y)) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => eqStrW p (j + 1) mm x y)
    (fun j s₀ => eqStr_specW p hX.lEqStr (j + 1) s₀ x y) fun j m s hS => ?_
  rw [eqStrW.arm1]; unfold eqStr
  refine Sim.ntB ((pinSlot_ref p hX.lPinAt 5 pinString rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hX.toMasterProg (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  exact Sim.ntRet ((eqAt1_ref hX.toDmProg2 (r2.headD 0) x y).simG hS2 hg2) fun _ _ _ _ _ h => h

/-- **`of_list_bytes_eq(v)` refines `ofListBytesEq`**: the two sides of `String.ofList`'s bytes'
comparison. -/
@[refines ConRon.Arena.ofListBytesEq]
theorem ofListBytesEq_ref (hX : OfListStmtsProg p) (v : Word) :
    CallRef p "of_list_bytes_eq" [v] (fun m s => StageR vis fe m s ∧ H v)
      (ofListBytesEq (decE v)) (KeepPost vis fe decW2E) := by
  refine CallRef.of_sim (M := fun j mm => ofListBytesEqW p (j + 1) mm v)
    (fun j s₀ => ofListBytesEq_specW p hX.lOfListBytesEq (j + 1) s₀ v) fun j m s ⟨hS, hv⟩ => ?_
  rw [ofListBytesEqW.arm1]; unfold ofListBytesEq
  have hM := hX.toMasterProg
  refine Sim.ntB ((listCharTy_ref hX).simG hS (.refl m)) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 0 (r1.headD 0) hl1).simG hS1 hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM v (r2.headD 0)).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 5 pinString rfl).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((mkProj_ref hM (r4.headD 0) 0 (r3.headD 0)).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 53 pinListUtf8Encode rfl).simG hS5 hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((natAp1_ref hX.toNatEqProg (r6.headD 0) (r2.headD 0)).simG ⟨hS6, hl6, hl2⟩ hg6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  exact Sim.ret ⟨hS7, hg7, hl5, hl7, rfl, rfl⟩

/-- The last `ntBW` step of a model whose twin is the callee alone (`op = op >>= pure`). -/
theorem Sim.ntLast {α γ : Type} {body : List Word → Mem → Option (γ × Mem)}
    {mo : Option (List Word × Mem)} {op : AM α} {a : AState} {Q : List Word → α → Mem → AState → Prop}
    {R : γ → α → Mem → AState → Prop} (h1 : Sim mo op a Q)
    (h2 : ∀ r x m₁ a₁, Q r x m₁ a₁ → Sim (body r m₁) (pure x) a₁ R) : Sim (ntBW mo body) op a R := by
  have := Sim.ntB (g := pure) h1 h2
  rwa [bind_pure] at this

/-! ## The context record -/

/-- The context's nine terms in the record's order. -/
def olCtxWords (c : OfListCtxA) : List EIdx :=
  [c.charTy, c.listChar, c.listU8, c.c, c.n, c.l, c.t, c.validT, c.heq]

/-- **The context record** at `cx`: nine handle words decoding to the twin's `OfListCtxA`. -/
def OfListCtxR (m : Mem) (cx : Word) (c : OfListCtxA) : Prop :=
  ∃ ws : List Word, WordsAt m cx.toNat ws ∧ (∀ w ∈ ws, H w) ∧ ws.map decI = olCtxWords c

/-- The result word of `of_list_ctx`. -/
def decOlCtx (m : Mem) (r : List Word) (c : OfListCtxA) : Prop := OfListCtxR m (r.headD 0) c

theorem OfListCtxR.grow {m m' : Mem} {cx : Word} {c : OfListCtxA} (h : OfListCtxR m cx c)
    (hg : IWGrow m m') : OfListCtxR m' cx c := by
  obtain ⟨ws, hw, hH, hmap⟩ := h
  exact ⟨ws, hw.grow hg, hH, hmap⟩

/-- **Field `j` of the context record**, read at a word `x` pointing at it. -/
theorem OfListCtxR.rd {m : Mem} {cx : Word} {c : OfListCtxA} (h : OfListCtxR m cx c) (j : Nat)
    (hj : j < 9) (x : Word) (hx : x.toNat = cx.toNat + j) :
    H (rdW (m.arr64 IW) x) ∧ decI (rdW (m.arr64 IW) x) = (olCtxWords c)[j]'(by simp [olCtxWords]; omega) := by
  obtain ⟨ws, hw, hH, hmap⟩ := h
  have hlen : ws.length = 9 := by simpa [olCtxWords] using congrArg List.length hmap
  rw [hw.rd (j := j) (by omega) hx]
  refine ⟨hH _ (List.getElem_mem _), ?_⟩
  have := List.getElem_of_eq hmap (i := j) (by simp; omega)
  rw [List.getElem_map] at this
  exact this

theorem OfListCtxR.bound {m : Mem} {cx : Word} {c : OfListCtxA} (h : OfListCtxR m cx c) :
    cx.toNat + 9 ≤ iwTop m := by
  obtain ⟨ws, hw, -, hmap⟩ := h
  have hlen : ws.length = 9 := by simpa [olCtxWords] using congrArg List.length hmap
  have := hw.1; omega

/-- The twin's `ofListCtx` past `valid t`: `h' := fvar 3 : valid t`, `heq`. -/
def ofListCtxTail (ofl l t validT : EIdx) : AM EIdx := do
  let h1 ← internE (.fvar 3 validT)
  let ol ← internE (.app ofl l)
  let rhs ← ofBA t h1
  let heq ← eqStr ol rhs
  pure heq

theorem ofListCtx_split (ofl : EIdx) : ofListCtx ofl = (do
    let chn ← pinChar
    let charTy ← constE chn
    let c ← internE (.fvar 0 charTy)
    let n ← charCode c
    let listChar ← listCharTy
    let l ← internE (.fvar 1 listChar)
    let listU8 ← listU8Ty
    let t ← internE (.fvar 2 listU8)
    let validT ← utf8Valid t
    let heq ← ofListCtxTail ofl l t validT
    pure (⟨charTy, listChar, listU8, c, n, l, t, validT, heq⟩ : OfListCtxA)) := by
  simp only [ofListCtx, ofListCtxTail, bind_assoc]

/-- **`of_list_ctx_rest(q, ofl)` refines `ofListCtxTail`** at the record's words `l`, `t`,
`valid t` (`IW[q + 5‥q + 8)`): the equation written to `IW[q + 8]`. -/
theorem ofListCtxRest_ref (hX : OfListStmtsProg p) (q ofl l t v : Word) :
    CallRef p "of_list_ctx_rest" [q, ofl]
      (fun m s => StageR vis fe m s ∧ iwA m (q.toNat + 5) = some l ∧ iwA m (q.toNat + 6) = some t ∧
        iwA m (q.toNat + 7) = some v ∧ H l ∧ H v ∧ q.toNat + 9 ≤ iwTop m)
      (ofListCtxTail (decE ofl) (decI l) (decI t) (decI v))
      (fun m m' a' _ x => ∃ mX w, m' = mX.set64 IW (q + 8) w ∧ StageR vis fe mX a' ∧
        IWGrow m mX ∧ H w ∧ decI w = x) := by
  refine CallRef.of_sim (M := fun j mm => ofListCtxRestW p (j + 1) mm q ofl)
    (fun j s₀ => ofListCtxRest_specW p hX.lOfListCtxRest (j + 1) s₀ q ofl)
    fun j m s ⟨hS, h5, h6, h7, hl, hv, hb⟩ => ?_
  rw [ofListCtxRestW.arm1]; unfold ofListCtxTail
  have hM := hX.toMasterProg
  have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
  have e5 : (q + 5).toNat = q.toNat + 5 := L.toNat_add_of_lt _ _ (by
    rw [show (5 : Word).toNat = 5 from rfl]; omega)
  have e6 : (q + 6).toNat = q.toNat + 6 := L.toNat_add_of_lt _ _ (by
    rw [show (6 : Word).toNat = 6 from rfl]; omega)
  have e7 : (q + 7).toNat = q.toNat + 7 := L.toNat_add_of_lt _ _ (by
    rw [show (7 : Word).toNat = 7 from rfl]; omega)
  rw [rdW_iw_of h7 e7]
  refine Sim.ntB ((internFVar_ref hM 3 v hv).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  rw [rdW_iw_grow (x := q + 5) hg1 (by omega), rdW_iw_of h5 e5]
  refine Sim.ntB ((mkApp_ref hM ofl l).simG hS1 hg1) fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  rw [rdW_iw_grow (x := q + 6) hg2 (by omega), rdW_iw_of h6 e6]
  refine Sim.ntB ((ofBA_ref hX t (r1.headD 0)).simG ⟨hS2, hl1⟩ hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntLast ((eqStr_ref hX (r2.headD 0) (r3.headD 0)).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  exact Sim.ret ⟨m4, r4.headD 0, rfl, hS4, hg4, hl4, rfl⟩

/-- **`of_list_ctx(ofl)` refines `ofListCtx`**: the 9-word context record (`decOlCtx`). -/
@[refines ConRon.Arena.ofListCtx]
theorem ofListCtx_ref (hX : OfListStmtsProg p) (ofl : Word) :
    CallRef p "of_list_ctx" [ofl] (StageR vis fe) (ofListCtx (decE ofl)) (KeepPost vis fe decOlCtx) := by
  refine CallRef.of_sim (M := fun j mm => ofListCtxW p (j + 1) mm ofl)
    (fun j s₀ => ofListCtx_specW p hX.lOfListCtx (j + 1) s₀ ofl) fun j m s hS => ?_
  rw [ofListCtxW.arm1, ofListCtx_split]
  have hM := hX.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 10 pinChar rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 0 (r2.headD 0) hl2).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((charCode_ref hX.toByteBaseProg (r3.headD 0)).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((listCharTy_ref hX).simG hS4 hg4) fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 1 (r5.headD 0) hl5).simG hS5 hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((listU8Ty_ref hX.toStrStmtsProg).simG hS6 hg6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 2 (r7.headD 0) hl7).simG hS7 hg7)
    fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  refine Sim.ntB ((utf8Valid_ref hX.toStrStmtsProg (r8.headD 0)).simG hS8 hg8)
    fun r9 _ m9 a9 ⟨hS9, hg9, hl9, rfl⟩ => ?_
  -- the record
  refine (iwAlloc_fref p hX.lIwAlloc 9).simB hS9.iw fun r10 m10 h10 => ?_
  obtain ⟨hq10, -, hk10, -, ht10⟩ := h10
  have hq : (r10.headD 0).toNat = iwTop m9 := by rw [hq10]; rfl
  have ht10' : iwTop m10 = iwTop m9 + 9 := ht10
  have hlt : iwTop m10 < 2 ^ 64 := UInt64.toNat_lt _
  let ws8 := [r2.headD 0, r5.headD 0, r7.headD 0, r3.headD 0, r4.headD 0, r6.headD 0, r8.headD 0,
    r9.headD 0]
  have e10 : (((((((m10.set64 IW (r10.headD 0) (r2.headD 0)).set64 IW (r10.headD 0 + 1)
      (r5.headD 0)).set64 IW (r10.headD 0 + 2) (r7.headD 0)).set64 IW (r10.headD 0 + 3)
      (r3.headD 0)).set64 IW (r10.headD 0 + 4) (r4.headD 0)).set64 IW (r10.headD 0 + 5)
      (r6.headD 0)).set64 IW (r10.headD 0 + 6) (r8.headD 0)).set64 IW (r10.headD 0 + 7)
      (r9.headD 0) = wrIW m10 (r10.headD 0) ws8 := by
    simp only [ws8, wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  rw [e10]
  obtain ⟨hSw, hGw, htw, hgetw⟩ := wrIW_above (ws := ws8) (q := r10.headD 0) (hk10.2 _ _ _ hS9)
    hk10.1 (by omega) (by simp only [ws8, List.length_cons, List.length_nil]; omega)
  have hWw : WordsAt (wrIW m10 (r10.headD 0) ws8) (r10.headD 0).toNat ws8 := by
    refine ⟨by rw [htw]; simp only [ws8, List.length_cons, List.length_nil]; omega, fun j hj => ?_⟩
    simp only [iwA, aread_apply]
    rw [hgetw, ite_eq_left (by omega)]
    simp
  have hw : ∀ j (hj : j < 8), iwA (wrIW m10 (r10.headD 0) ws8) ((r10.headD 0).toNat + j) =
      some (ws8[j]'(by simp [ws8]; omega)) := fun j hj => by
    rw [hWw.2 j (by simp [ws8]; omega)]; simp
  -- the equation
  refine Sim.ntB ((ofListCtxRest_ref hX (r10.headD 0) ofl (r6.headD 0) (r8.headD 0) (r9.headD 0)).sim
    ⟨hSw, hw 5 (by decide), hw 6 (by decide), hw 7 (by decide), hl6, hl9,
      by rw [htw]; omega⟩) fun r11 _ m11 a11 ⟨mX, w, hmX, hSX, hgX, hwH, hwd⟩ => ?_
  subst hmX hwd
  have hGX := hGw.trans hgX
  have e8 : (r10.headD 0 + 8).toNat = (r10.headD 0).toNat + 8 := L.toNat_add_of_lt _ _ (by
    rw [show (8 : Word).toNat = 8 from rfl]; omega)
  obtain ⟨hSf, hGf, htf, hgetf⟩ := wrIW_above (ws := [w]) (q := r10.headD 0 + 8) hSX hGX
    (by rw [e8]; omega) (by rw [e8]; have := hgX.iw; simp only [List.length_singleton]; omega)
  have ef : wrIW mX (r10.headD 0 + 8) [w] = mX.set64 IW (r10.headD 0 + 8) w := rfl
  rw [ef] at hSf hGf htf hgetf
  refine Sim.ret ⟨hSf, hg9.trans hGf, ws8 ++ [w], ⟨?_, fun j hj => ?_⟩, ?_, rfl⟩
  · rw [htf]; have := hgX.iw; simp only [ws8, List.length_append, List.length_cons,
      List.length_nil, List.headD_cons]; omega
  · simp only [ws8, List.length_append, List.length_cons, List.length_nil] at hj
    simp only [iwA, aread_apply, List.headD_cons]
    rw [hgetf, e8]
    by_cases h8 : j = 8
    · subst h8; simp [ws8]
    · rw [ite_eq_right (by simp only [List.length_singleton]; omega)]
      have := (hWw.grow hgX).2 j (by simp [ws8]; omega)
      simp only [iwA, aread_apply] at this
      rw [this]
      simp only [ws8]
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega
  · intro x hx
    simp only [ws8, List.mem_append, List.mem_cons, List.not_mem_nil] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h) | rfl | h <;>
      first | assumption | exact absurd h (by simp)

/-! ## One range's statement -/

private theorem rdW_setIW_ne (m : Mem) (d v x : Word) (h : x.toNat ≠ d.toNat) :
    rdW ((m.set64 IW d v).arr64 IW) x = rdW (m.arr64 IW) x := by
  simp only [rdW]
  rw [Mem.arr64_set64_same, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  simp [Ne.symm h]

private theorem toNat_add3 (x : Word) (c : Word) (y : Word) (h : x.toNat + c.toNat + y.toNat < 2 ^ 64) :
    (x + c + y).toNat = x.toNat + c.toNat + y.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_add]; omega

/-- **`of_list_step_tys`' copy loop**: the hypotheses `IW[ho + i‥ho + hl)` (below `m0`'s top)
copied to `IW[q + 5 + i‥q + 5 + hl)` (above it), nothing else of `IW` changed. -/
theorem stepTysLoop {m0 : Mem} {a : AState} {ho hl q : Word} (hq : iwTop m0 ≤ q.toNat)
    (hb : ho.toNat + hl.toNat ≤ iwTop m0) (hfit : q.toNat + 5 + hl.toNat < 2 ^ 64) :
    ∀ (k : Nat) (M M' : Mem) (i : Word), i.toNat ≤ hl.toNat → StageR vis fe M a → IWGrow m0 M →
      q.toNat + 5 + hl.toNat ≤ iwTop M → ofListStepTysW.loop1 p k M ho hl q i = some M' →
      StageR vis fe M' a ∧ IWGrow m0 M' ∧ iwTop M' = iwTop M ∧
      (∀ x, (x < q.toNat + 5 + i.toNat ∨ q.toNat + 5 + hl.toNat ≤ x) →
        (M'.arr64 IW)[x]? = (M.arr64 IW)[x]?) ∧
      (∀ j, i.toNat ≤ j → j < hl.toNat →
        (M'.arr64 IW)[q.toNat + 5 + j]? = (m0.arr64 IW)[ho.toNat + j]?) := by
  intro k
  induction k with
  | zero => intro M M' i _ _ _ _ h; rw [ofListStepTysW.loop1.eq_1] at h; cases h
  | succ k ih =>
    intro M M' i hi hS hG hT h
    by_cases hlt : i < hl
    · rw [ofListStepTysW.loop1.arm1 _ _ _ _ _ _ _ hlt] at h
      have hilt : i.toNat < hl.toNat := UInt64.lt_iff_toNat_lt.mp hlt
      have ex : (q + 5 + i).toNat = q.toNat + 5 + i.toNat := toNat_add3 _ _ _ (by
        rw [show (5 : Word).toNat = 5 from rfl]; omega)
      have eh : (ho + i).toNat = ho.toNat + i.toNat := L.toNat_add_of_lt _ _ (by
        have := UInt64.toNat_lt (iwTop m0 |>.toUInt64); have : iwTop m0 ≤ q.toNat := hq; omega)
      have ei1 : (i + 1).toNat = i.toNat + 1 := L.toNat_add_of_lt _ _ (by
        rw [show (1 : Word).toNat = 1 from rfl]; omega)
      obtain ⟨hS1, hG1, ht1, hget1⟩ := wrIW_above (ws := [rdW (M.arr64 IW) (ho + i)])
        (q := q + 5 + i) hS hG (by rw [ex]; omega)
        (by rw [ex]; simp only [List.length_singleton]; omega)
      have ew : wrIW M (q + 5 + i) [rdW (M.arr64 IW) (ho + i)] =
          M.set64 IW (q + 5 + i) (rdW (M.arr64 IW) (ho + i)) := rfl
      rw [ew] at hS1 hG1 ht1 hget1
      obtain ⟨hS', hG', ht', hout, hin⟩ := ih _ M' (i + 1) (by rw [ei1]; omega) hS1 hG1
        (by rw [ht1]; exact hT) h
      refine ⟨hS', hG', by rw [ht', ht1], fun x hx => ?_, fun j hj1 hj2 => ?_⟩
      · rw [hout x (by rw [ei1]; omega), hget1 x, ite_eq_right (by
          rw [ex]; simp only [List.length_singleton]; omega)]
      · by_cases hji : j = i.toNat
        · subst hji
          rw [hout _ (by rw [ei1]; omega), hget1, ite_eq_left (by
            rw [ex]; simp only [List.length_singleton]; omega)]
          have hsz : ho.toNat + i.toNat < (M.arr64 IW).size := by
            have := hS.iw.iw; have := hG.iw
            omega
          rw [ex, Nat.sub_self, ← hG.iwGet _ (by omega)]
          simp [rdW, eh, Array.getElem?_eq_getElem hsz]
        · exact hin j (by rw [ei1]; omega) hj2
    · have hi' : i.toNat = hl.toNat := by
        have : ¬ i.toNat < hl.toNat := fun h' => hlt (UInt64.lt_iff_toNat_lt.mpr h')
        omega
      rw [ofListStepTysW.loop1.arm2 _ _ _ _ _ _ _ hlt] at h
      cases h
      exact ⟨hS, hG, rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩

theorem decHL_append' {κ : IdxKind} {m : Mem} {o : Nat} {xs ys : List (Idx κ)}
    (h1 : decHL m o xs.length = some xs) (h2 : decHL m (o + xs.length) ys.length = some ys) :
    decHL m o (xs ++ ys).length = some (xs ++ ys) := by
  apply decHL_of_get
  intro j hj
  by_cases hjx : j < xs.length
  · rw [List.getElem_append_left hjx]; exact decHL_getI h1 j hjx
  · rw [List.getElem_append_right (by omega)]
    have := decHL_getI h2 (j - xs.length) (by simp at hj; omega)
    rwa [show o + xs.length + (j - xs.length) = o + j by omega] at this

private theorem wr5_eq (μ : Mem) (q a b c d e : Word) :
    ((((μ.set64 IW q a).set64 IW (q + 1) b).set64 IW (q + 2) c).set64 IW (q + 3) d).set64 IW
      (q + 4) e = wrIW μ q [a, b, c, d, e] := by
  simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]

/-- **`of_list_step_tys(cx, ho, hl, vbt)`**: the binder types `[Char, List Char, List UInt8,
valid t, heq] ++ hyps ++ [valid bt]` of a range's statement, a fresh `IW` slice. -/
theorem ofListStepTys_fref (hX : OfListStmtsProg p) (cx ho hl vbt : Word) (c : OfListCtxA)
    (hyps : List EIdx) :
    ∀ (n : Nat) (m : Mem) (a : AState) (r : List Word) (m' : Mem), StageR vis fe m a →
      OfListCtxR m cx c → decHL m ho.toNat hl.toNat = some hyps → ho.toNat + hl.toNat ≤ iwTop m →
      hl.toNat ≤ 2 → H vbt → callW p n "of_list_step_tys" [cx, ho, hl, vbt] m = some (r, m') →
      StageR vis fe m' a ∧ IWGrow m m' ∧
      decHL m' (r.headD 0).toNat (r.tail.headD 0).toNat =
        some ([c.charTy, c.listChar, c.listU8, c.validT, c.heq] ++ hyps ++ [decI vbt]) ∧
      (r.headD 0).toNat + (r.tail.headD 0).toNat ≤ iwTop m' ∧ iwTop m ≤ (r.headD 0).toNat := by
  intro n m a r m' hS hC hd hb hl2 hv h
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  have hw := callW_model (M := fun mm => ofListStepTysW p (n + 1) mm cx ho hl vbt)
    (ofListStepTys_specW p hX.lOfListStepTys (n + 1) · cx ho hl vbt) h
  rw [ofListStepTysW.arm1] at hw
  obtain ⟨r1, μ, h1, hw⟩ := ntBW_some hw
  obtain ⟨hq1, -, hk1, hroom, ht1⟩ := iwAlloc_fref p hX.lIwAlloc (6 + hl) n m r1 μ hS.iw h1
  have hsz := hS.iw.iwSize
  have hqn : (r1.headD 0).toNat = iwTop m := by rw [hq1]; rfl
  have h6 : (6 + hl).toNat = 6 + hl.toNat := L.toNat_add_of_lt _ _ (by
    rw [show (6 : Word).toNat = 6 from rfl]; omega)
  have ht1' : iwTop μ = iwTop m + 6 + hl.toNat := by rw [ht1, h6]; omega
  have hlt : iwTop μ < 2 ^ 64 := UInt64.toNat_lt _
  have hcb := hC.bound
  have hSμ := hk1.2 _ _ _ hS
  have hCμ := hC.grow hk1.1
  have eq1 : (r1.headD 0 + 1).toNat = (r1.headD 0).toNat + 1 := L.toNat_add_of_lt _ _ (by
    rw [show (1 : Word).toNat = 1 from rfl]; omega)
  have eq2 : (r1.headD 0 + 2).toNat = (r1.headD 0).toNat + 2 := L.toNat_add_of_lt _ _ (by
    rw [show (2 : Word).toNat = 2 from rfl]; omega)
  have eq3 : (r1.headD 0 + 3).toNat = (r1.headD 0).toNat + 3 := L.toNat_add_of_lt _ _ (by
    rw [show (3 : Word).toNat = 3 from rfl]; omega)
  have eq4 : (r1.headD 0 + 4).toNat = (r1.headD 0).toNat + 4 := L.toNat_add_of_lt _ _ (by
    rw [show (4 : Word).toNat = 4 from rfl]; omega)
  have ec1 : (cx + 1).toNat = cx.toNat + 1 := L.toNat_add_of_lt _ _ (by
    rw [show (1 : Word).toNat = 1 from rfl]; omega)
  have ec2 : (cx + 2).toNat = cx.toNat + 2 := L.toNat_add_of_lt _ _ (by
    rw [show (2 : Word).toNat = 2 from rfl]; omega)
  have ec7 : (cx + 7).toNat = cx.toNat + 7 := L.toNat_add_of_lt _ _ (by
    rw [show (7 : Word).toNat = 7 from rfl]; omega)
  have ec8 : (cx + 8).toNat = cx.toNat + 8 := L.toNat_add_of_lt _ _ (by
    rw [show (8 : Word).toNat = 8 from rfl]; omega)
  simp (disch := omega) only [rdW_setIW_ne] at hw
  rw [wr5_eq] at hw
  -- the header
  obtain ⟨hS0, hG0, ht0, hget0⟩ := wrIW_above (ws := [rdW (μ.arr64 IW) cx,
    rdW (μ.arr64 IW) (cx + 1), rdW (μ.arr64 IW) (cx + 2), rdW (μ.arr64 IW) (cx + 7),
    rdW (μ.arr64 IW) (cx + 8)]) (q := r1.headD 0) hSμ hk1.1 (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega)
  unfold ofListStepTysW.k_loop1 at hw
  split at hw
  · cases hw
  rename_i M' hL
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  -- the hypotheses
  obtain ⟨hS', hG', ht', hout, hin⟩ := stepTysLoop (vis := vis) (fe := fe) (a := a) (p := p)
    (m0 := m) (ho := ho) (hl := hl) (q := r1.headD 0) (by omega) hb (by omega) (n + 1) _ M' 0
    (by simp) hS0 hG0 (by rw [ht0]; omega) hL
  -- the last binder
  have e5 : (r1.headD 0 + 5 + hl).toNat = (r1.headD 0).toNat + 5 + hl.toNat := toNat_add3 _ _ _ (by
    rw [show (5 : Word).toNat = 5 from rfl]; omega)
  obtain ⟨hSf, hGf, htf, hgetf⟩ := wrIW_above (ws := [vbt]) (q := r1.headD 0 + 5 + hl) hS' hG'
    (by rw [e5]; omega) (by rw [e5, ht', ht0]; simp only [List.length_singleton]; omega)
  have ef : wrIW M' (r1.headD 0 + 5 + hl) [vbt] = M'.set64 IW (r1.headD 0 + 5 + hl) vbt := rfl
  rw [ef] at hSf hGf htf hgetf
  simp only [List.headD_cons, List.tail_cons]
  have hlen := decHL_length m hd
  refine ⟨hSf, hGf, ?_, by rw [h6, htf, ht', ht0]; omega, by omega⟩
  rw [h6]
  have hfin : ∀ x, x < (r1.headD 0).toNat + 5 + hl.toNat →
      ((M'.set64 IW (r1.headD 0 + 5 + hl) vbt).arr64 IW)[x]? = (M'.arr64 IW)[x]? := fun x hx => by
    rw [hgetf, ite_eq_right (by rw [e5]; simp only [List.length_singleton]; omega)]
  -- header
  have hhd : (decHL (M'.set64 IW (r1.headD 0 + 5 + hl) vbt) (r1.headD 0).toNat
      [rdW (μ.arr64 IW) cx, rdW (μ.arr64 IW) (cx + 1), rdW (μ.arr64 IW) (cx + 2),
        rdW (μ.arr64 IW) (cx + 7), rdW (μ.arr64 IW) (cx + 8)].length : Option (List EIdx)) =
      some ([rdW (μ.arr64 IW) cx, rdW (μ.arr64 IW) (cx + 1), rdW (μ.arr64 IW) (cx + 2),
        rdW (μ.arr64 IW) (cx + 7), rdW (μ.arr64 IW) (cx + 8)].map decI) := by
    obtain ⟨w0, d0⟩ := hCμ.rd 0 (by decide) cx (by simp)
    obtain ⟨w1, d1⟩ := hCμ.rd 1 (by decide) (cx + 1) ec1
    obtain ⟨w2, d2⟩ := hCμ.rd 2 (by decide) (cx + 2) ec2
    obtain ⟨w7, d7⟩ := hCμ.rd 7 (by decide) (cx + 7) ec7
    obtain ⟨w8, d8⟩ := hCμ.rd 8 (by decide) (cx + 8) ec8
    refine decHL_words _ _ _ (allH_cons w0 (allH_cons w1 (allH_cons w2 (allH_cons w7 (allH_cons w8
      allH_nil))))) fun j hj => ?_
    simp only [List.length_cons, List.length_nil] at hj
    simp only [iwA, aread_apply]
    rw [hfin _ (by omega), hout _ (Or.inl (by simp; omega)), hget0, ite_eq_left (by
      simp only [List.length_cons, List.length_nil]; omega)]
    simp
  obtain ⟨-, d0⟩ := hCμ.rd 0 (by decide) cx (by simp)
  obtain ⟨-, d1⟩ := hCμ.rd 1 (by decide) (cx + 1) ec1
  obtain ⟨-, d2⟩ := hCμ.rd 2 (by decide) (cx + 2) ec2
  obtain ⟨-, d7⟩ := hCμ.rd 7 (by decide) (cx + 7) ec7
  obtain ⟨-, d8⟩ := hCμ.rd 8 (by decide) (cx + 8) ec8
  simp only [List.map_cons, List.map_nil, d0, d1, d2, d7, d8, olCtxWords] at hhd
  -- the copied hypotheses
  have hmid : decHL (M'.set64 IW (r1.headD 0 + 5 + hl) vbt) ((r1.headD 0).toNat + 5) hyps.length =
      some hyps := by
    apply decHL_of_get
    intro j hj
    have := decHL_getI hd j (by omega)
    rw [← this]
    simp only [iwH, hd?, iwA, aread_apply]
    rw [hfin _ (by omega), hin j (by simp) (by omega)]
  -- the last
  have hlast : (decHL (M'.set64 IW (r1.headD 0 + 5 + hl) vbt) ((r1.headD 0).toNat + 5 + hyps.length)
      [vbt].length : Option (List EIdx)) = some ([vbt].map decI) := by
    refine decHL_words _ _ _ (allH_cons hv allH_nil) fun j hj => ?_
    simp only [List.length_singleton] at hj
    simp only [iwA, aread_apply]
    rw [hgetf, ite_eq_left (by rw [e5]; simp only [List.length_singleton]; omega)]
    rw [e5]; congr 1; omega
  have hmid' : (decHL (M'.set64 IW (r1.headD 0 + 5 + hl) vbt) ((r1.headD 0).toNat +
      [c.charTy, c.listChar, c.listU8, c.validT, c.heq].length) hyps.length :
      Option (List EIdx)) = some hyps := hmid
  have hlast' : (decHL (M'.set64 IW (r1.headD 0 + 5 + hl) vbt) ((r1.headD 0).toNat +
      ([c.charTy, c.listChar, c.listU8, c.validT, c.heq] ++ hyps).length) [(decI vbt : EIdx)].length :
      Option (List EIdx)) = some [decI vbt] := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    simpa [Nat.add_assoc] using hlast
  have := decHL_append' (decHL_append' hhd hmid') hlast'
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  rw [show 6 + hl.toNat = 5 + hyps.length + 1 by omega]
  exact this

/-- **A statement record above `t`**: `StmtAt` with the record and its hypotheses' slice at or
above `t` (a builder's fresh records, untouched by writes below `t`). -/
def StmtAbove (t : Nat) (m : Mem) (q : Word) (st : List EIdx × EIdx) : Prop :=
  ∃ ho hl e : Word, Rec3At m q ho hl e ∧ t ≤ q.toNat ∧ t ≤ ho.toNat ∧
    ho.toNat + hl.toNat ≤ iwTop m ∧ decHL m ho.toNat hl.toNat = some st.1 ∧ H e ∧ st.2 = decE e

theorem StmtAbove.toAt {t : Nat} {m : Mem} {q : Word} {st : List EIdx × EIdx}
    (h : StmtAbove t m q st) : StmtAt m q st := by
  obtain ⟨ho, hl, e, h3, -, -, hb, hd, he, hs⟩ := h
  exact ⟨ho, hl, e, h3, hb, hd, he, hs⟩

/-- `StmtAbove` across a memory that agrees with `m` at and above `t`, below `m`'s top. -/
theorem StmtAbove.agree {t : Nat} {m m' : Mem} {q : Word} {st : List EIdx × EIdx}
    (h : StmtAbove t m q st) (ht : iwTop m ≤ iwTop m')
    (hag : ∀ i, t ≤ i → i < iwTop m → iwA m' i = iwA m i) : StmtAbove t m' q st := by
  obtain ⟨ho, hl, e, ⟨h3, h0, h1, h2⟩, hq, hho, hb, hd, he, hs⟩ := h
  refine ⟨ho, hl, e, ⟨by omega, by rw [hag _ (by omega) (by omega)]; exact h0,
    by rw [hag _ (by omega) (by omega)]; exact h1, by rw [hag _ (by omega) (by omega)]; exact h2⟩,
    hq, hho, by omega, ?_, he, hs⟩
  have hlen := decHL_length m hd
  rw [← hlen]
  apply decHL_of_get
  intro j hj
  rw [← decHL_getI hd j (by omega)]
  simp only [iwH, hd?]
  rw [hag (ho.toNat + j) (by omega) (by omega)]

theorem StmtAbove.grow {t : Nat} {m m' : Mem} {q : Word} {st : List EIdx × EIdx}
    (h : StmtAbove t m q st) (hg : IWGrow m m') : StmtAbove t m' q st :=
  h.agree hg.iw fun i _ hi => by simp only [iwA, aread_apply]; exact hg.iwGet i hi

/-- **`of_list_step(ofl, cx, ho, hl, bo, bl)` refines `ofListStep`**: one range's statement
record (`decStmt`), its hypotheses `IW[ho‥ho + hl)`, its bytes `IW[bo‥bo + bl)`. -/
@[refines ConRon.Arena.ofListStep]
theorem ofListStep_ref (hX : OfListStmtsProg p) (ofl cx ho hl bo bl : Word) (c : OfListCtxA)
    (hyps bs : List EIdx) :
    CallRef p "of_list_step" [ofl, cx, ho, hl, bo, bl]
      (fun m s => StageR vis fe m s ∧ OfListCtxR m cx c ∧ decHL m ho.toNat hl.toNat = some hyps ∧
        ho.toNat + hl.toNat ≤ iwTop m ∧ hl.toNat ≤ 2 ∧ decHL m bo.toNat bl.toNat = some bs ∧
        bo.toNat + bl.toNat ≤ iwTop m)
      (ofListStep (decE ofl) c hyps bs)
      (fun m m' a' r x => StageR vis fe m' a' ∧ IWGrow m m' ∧ StmtAbove (iwTop m) m' (r.headD 0) x) := by
  refine CallRef.of_sim (M := fun j mm => ofListStepW p (j + 1) mm ofl cx ho hl bo bl)
    (fun j s₀ => ofListStep_specW p hX.lOfListStep (j + 1) s₀ ofl cx ho hl bo bl)
    fun j m s ⟨hS, hC, hd, hb, hl2, hdb, hbb⟩ => ?_
  rw [ofListStepW.arm1]; unfold ofListStep
  have hM := hX.toMasterProg
  have hcb := hC.bound
  have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
  have ec : ∀ k : Word, k.toNat < 9 → (cx + k).toNat = cx.toNat + k.toNat := fun k hk =>
    L.toNat_add_of_lt _ _ (by omega)
  obtain ⟨ht, dt⟩ := hC.rd 6 (by decide) (cx + 6) (ec 6 (by decide))
  refine Sim.ntB (((bytesOnto_ref hX.toStrStmtsProg _ ht bs bo bl).simG ⟨hS, hdb, hbb⟩
    (.refl m)).congr (by rw [decE_eq, dt]; rfl)) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((utf8Valid_ref hX.toStrStmtsProg (r1.headD 0)).simG hS1 hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2', rfl⟩ => ?_
  have hlen := decHL_length m hd
  have e5 : (5 + hl).toNat = 5 + hyps.length := by
    rw [L.toNat_add_of_lt _ _ (by rw [show (5 : Word).toNat = 5 from rfl]; omega), hlen]; rfl
  refine Sim.ntB (((internFVar_ref hM (5 + hl) (r2.headD 0) hl2').simG hS2 hg2).congr
    (by rw [e5]; rfl)) fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((ofBA_ref hX (r1.headD 0) (r3.headD 0)).simG ⟨hS3, hl3⟩ hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 9 pinListCons rfl).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((constEZero_ref hX.toByteBaseProg (r5.headD 0)).simG ⟨hS5, hl5⟩ hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  obtain ⟨-, d0⟩ := (hC.grow hg6).rd 0 (by decide) cx (by simp)
  refine Sim.ntB (((mkApp_ref hM (r6.headD 0) (rdW (m6.arr64 IW) cx)).simG hS6 hg6).congr
    (by rw [decE_eq (rdW _ cx), d0]; rfl)) fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  obtain ⟨-, d3⟩ := (hC.grow hg7).rd 3 (by decide) (cx + 3) (ec 3 (by decide))
  refine Sim.ntB (((mkApp_ref hM (r7.headD 0) (rdW (m7.arr64 IW) (cx + 3))).simG hS7 hg7).congr
    (by rw [decE_eq (rdW _ (cx + 3)), d3]; rfl)) fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  obtain ⟨-, d5⟩ := (hC.grow hg8).rd 5 (by decide) (cx + 5) (ec 5 (by decide))
  refine Sim.ntB (((mkApp_ref hM (r8.headD 0) (rdW (m8.arr64 IW) (cx + 5))).simG hS8 hg8).congr
    (by rw [decE_eq (rdW _ (cx + 5)), d5]; rfl)) fun r9 _ m9 a9 ⟨hS9, hg9, hl9, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM ofl (r9.headD 0)).simG hS9 hg9)
    fun r10 _ m10 a10 ⟨hS10, hg10, hl10, rfl⟩ => ?_
  refine Sim.ntB ((eqStr_ref hX (r10.headD 0) (r4.headD 0)).simG hS10 hg10)
    fun r11 _ m11 a11 ⟨hS11, hg11, hl11, rfl⟩ => ?_
  -- the binder types, then the record
  intro rf mf e
  obtain ⟨r12, m12, h12, e⟩ := ntBW_some e
  obtain ⟨hS12, hg12, hd12, hb12, ha12⟩ := ofListStepTys_fref hX cx ho hl (r2.headD 0) c hyps j m11 a11
    r12 m12 hS11 (hC.grow hg11) (by rw [decHL_grow hg11 hb]; exact hd) (Nat.le_trans hb hg11.iw)
    hl2 hl2' h12
  obtain ⟨r13, m13, h13, e⟩ := ntBW_some e
  have hR13 := rec3_fref p hX.lIwAlloc hX.lRec3 (r12.headD 0) (r12.tail.headD 0) (r11.headD 0) j
    m12 r13 m13 hS12.iw h13
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hgm := hg11.trans hg12
  have hq13 : (r13.headD 0).toNat = iwTop m12 := by rw [hR13.1]; rfl
  have hg13 := hR13.2.1.1
  exact ⟨_, a11, rfl, hR13.2.1.stage hS12, hgm.trans hg13, r12.headD 0, r12.tail.headD 0,
    r11.headD 0, rec3At_of_post hR13 hS12.iw, by simp only [List.headD_cons]; have := hgm.iw; omega,
    by have := hg11.iw; omega, Nat.le_trans hb12 hg13.iw, by rw [decHL_grow hg13 hb12]; exact hd12,
    hl11, rfl⟩

/-- **A range record above `t`**: `RangeAt` with the record and both slices at or above `t`. -/
def RangeAbove (t : Nat) (m : Mem) (q : Word) (x : List EIdx × List EIdx) : Prop :=
  ∃ ho hl bo bl : Word, WordsAt m q.toNat [ho, hl, bo, bl] ∧ t ≤ q.toNat ∧ t ≤ ho.toNat ∧
    t ≤ bo.toNat ∧ ho.toNat + hl.toNat ≤ iwTop m ∧ bo.toNat + bl.toNat ≤ iwTop m ∧
    decHL m ho.toNat hl.toNat = some x.1 ∧ decHL m bo.toNat bl.toNat = some x.2

theorem decHL_agreeAbove {κ : IdxKind} {t : Nat} {m m' : Mem} {o l : Nat} {xs : List (Idx κ)}
    (hd : decHL m o l = some xs) (ho : t ≤ o) (hb : o + l ≤ iwTop m)
    (hag : ∀ i, t ≤ i → i < iwTop m → iwA m' i = iwA m i) : decHL m' o l = some xs := by
  have hlen := decHL_length m hd
  rw [← hlen]
  apply decHL_of_get
  intro j hj
  rw [← decHL_getI hd j (by omega)]
  simp only [iwH, hd?]
  rw [hag (o + j) (by omega) (by omega)]

theorem RangeAbove.agree {t : Nat} {m m' : Mem} {q : Word} {x : List EIdx × List EIdx}
    (h : RangeAbove t m q x) (ht : iwTop m ≤ iwTop m')
    (hag : ∀ i, t ≤ i → i < iwTop m → iwA m' i = iwA m i) : RangeAbove t m' q x := by
  obtain ⟨ho, hl, bo, bl, ⟨hw1, hw2⟩, hq, hho, hbo, h1, h2, d1, d2⟩ := h
  refine ⟨ho, hl, bo, bl, ⟨by omega, fun j hj => ?_⟩, hq, hho, hbo, by omega, by omega,
    decHL_agreeAbove d1 hho h1 hag, decHL_agreeAbove d2 hbo h2 hag⟩
  rw [hag _ (by omega) (by simp at hj hw1; omega)]; exact hw2 j hj

theorem PtrsL.agreeAbove {t : Nat} {m m' : Mem} {o l : Nat} {xs : List (List EIdx × List EIdx)}
    (h : PtrsL (RangeAbove t) m o l xs) (hto : t ≤ o) (ht : iwTop m ≤ iwTop m')
    (hag : ∀ i, t ≤ i → i < iwTop m → iwA m' i = iwA m i) : PtrsL (RangeAbove t) m' o l xs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by omega, h2, fun j hj => ?_⟩
  obtain ⟨q, hq, hp⟩ := h3 j hj
  exact ⟨q, by rw [hag _ (by omega) (by omega)]; exact hq, hp.agree ht hag⟩

/-- **`of_list_steps_go(ofl, cx, ro, rl, dst)` refines `ofListStepsGo ofl cx out`** over the
ranges `rs` (the slice `(ro, rl)` of range records at or above `t`, hypotheses of at most two):
the statements `ys` appended to `out`, their records' pointers written into `IW[dst‥dst + rl)`
(above `m0`'s top, below `t`), the rest of `IW` below the top kept. -/
@[refines ConRon.Arena.ofListStepsGo]
theorem ofListStepsGo_ref (hX : OfListStmtsProg p) (ofl cx : Word) (c : OfListCtxA) (m0 : Mem)
    (t : Nat) :
    ∀ (rs : List (List EIdx × List EIdx)) (out : List (List EIdx × EIdx)) (ro rl dst : Word),
      CallRef p "of_list_steps_go" [ofl, cx, ro, rl, dst]
        (fun m s => StageR vis fe m s ∧ IWGrow m0 m ∧ OfListCtxR m0 cx c ∧
          PtrsL (RangeAbove t) m ro.toNat rl.toNat rs ∧ t ≤ ro.toNat ∧ (∀ x ∈ rs, x.1.length ≤ 2) ∧
          iwTop m0 ≤ dst.toNat ∧ dst.toNat + rl.toNat ≤ t)
        (ofListStepsGo (decE ofl) c out rs)
        (fun m m' a' _ x => StageR vis fe m' a' ∧ IWGrow m0 m' ∧
          (∀ i, i < iwTop m → (i < dst.toNat ∨ dst.toNat + rl.toNat ≤ i) → iwA m' i = iwA m i) ∧
          iwTop m ≤ iwTop m' ∧ ∃ ys, x = out ++ ys ∧ PtrsL StmtAt m' dst.toNat rl.toNat ys) := by
  intro rs
  induction rs with
  | nil =>
    intro out ro rl dst
    refine CallRef.of_sim (M := fun j mm => ofListStepsGoW p (j + 1) mm ofl cx ro rl dst)
      (fun j s₀ => ofListStepsGo_specW p hX.lOfListStepsGo (j + 1) s₀ ofl cx ro rl dst)
      fun j m s ⟨hS, hg0, _, hR, _, _, _, hb⟩ => ?_
    have hrl : rl = 0 := UInt64.toNat_inj.mp (by have := hR.2.1; simpa using this)
    rw [ofListStepsGoW.arm1 _ _ _ _ _ _ _ _ hrl]
    refine Sim.ret ⟨hS, hg0, fun _ _ _ => rfl, Nat.le_refl _, [], by simp, ?_⟩
    rw [hrl] at hb ⊢
    have := hR.1
    exact ⟨by simp at hb this ⊢; omega, rfl, fun j hj => by simp at hj⟩
  | cons rg rs ih =>
    intro out ro rl dst
    obtain ⟨hs, bs⟩ := rg
    refine CallRef.of_sim (M := fun j mm => ofListStepsGoW p (j + 1) mm ofl cx ro rl dst)
      (fun j s₀ => ofListStepsGo_specW p hX.lOfListStepsGo (j + 1) s₀ ofl cx ro rl dst)
      fun j m s ⟨hS, hg0, hC0, hR, hto, hlen2, hd0, hb⟩ => ?_
    have hRb := hR.1
    obtain ⟨hrl0, q, hq, -, hRA, hRrest, hro1, hrl1⟩ := hR.cons
    rw [ofListStepsGoW.arm2 _ _ _ _ _ _ _ _ hrl0]
    obtain ⟨ho, hln, bo, bl, hw, hqt, hot, hbt, hb1, hb2, hdh, hdb⟩ := hRA
    have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
    have hq4 : q.toNat + 4 ≤ iwTop m := by have := hw.1; simpa using this
    rw [hq, hw.rd (j := 0) (by simp) rfl, hw.rd (j := 1) (by simp) (L.toNat_add_one_of_lt (by omega)),
      hw.rd (j := 2) (by simp) (word_add_two (by omega)),
      hw.rd (j := 3) (by simp) (by rw [L.toNat_add_of_lt _ _ (by simp; omega)]; simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, ofListStepsGo]
    have hl2 : hln.toNat ≤ 2 := by
      rw [← decHL_length m hdh]; exact hlen2 _ (List.mem_cons_self ..)
    have hrlp : 0 < rl.toNat :=
      Nat.pos_of_ne_zero fun e => hrl0 (UInt64.toNat_inj.mp (by simpa using e))
    -- the step
    refine Sim.ntB ((ofListStep_ref hX ofl cx ho hln bo bl c hs bs).sim ⟨hS, hC0.grow hg0, hdh,
      hb1, hl2, hdb, hb2⟩) fun r1 st m1 a1 ⟨hS1, hg1, hst1⟩ => ?_
    -- the pointer into the slot `dst`
    have hdst : dst.toNat < iwTop m := by
      have := hS.iw.iw; have := hR.1; omega
    obtain ⟨hSw, hGw, htw, hgetw⟩ := wrIW_above (ws := [r1.headD 0]) (q := dst) hS1
      (hg0.trans hg1) hd0 (by have := hg1.iw; simp; omega)
    have ew : wrIW m1 dst [r1.headD 0] = m1.set64 IW dst (r1.headD 0) := rfl
    rw [ew] at hSw hGw htw hgetw
    have hd11 : (dst + 1).toNat = dst.toNat + 1 := L.toNat_add_one_of_lt (by omega)
    have hagw : ∀ i, t ≤ i → i < iwTop m → iwA (m1.set64 IW dst (r1.headD 0)) i = iwA m i := by
      intro i hi hit
      simp only [iwA, aread_apply]
      rw [hgetw i, ite_eq_right (by simp only [List.length_singleton]; omega), hg1.iwGet i hit]
    -- the rest
    refine Sim.ntRet ((ih (out ++ [st]) (ro + 1) (rl - 1) (dst + 1)).sim
      ⟨hSw, hGw, hC0, by
        rw [hro1, hrl1]; rw [hro1, hrl1] at hRrest
        exact hRrest.agreeAbove (by omega) (by rw [htw]; exact hg1.iw) hagw,
        by rw [hro1]; omega, fun x hx => hlen2 x (List.mem_cons_of_mem _ hx),
        by rw [hd11]; omega, by rw [hd11, hrl1]; omega⟩)
      fun _ x m5 a5 _ ⟨hS5, hg5, hf5, ht5, ys, hx, hys⟩ => ?_
    refine ⟨hS5, hg5, fun i hi hio => ?_, by rw [htw] at ht5; have := hg1.iw; omega,
      st :: ys, by simp [hx], ?_⟩
    · rw [hf5 i (by rw [htw]; have := hg1.iw; omega) (by rw [hd11, hrl1]; omega)]
      have hne : ¬ (dst.toNat ≤ i ∧ i < dst.toNat + [r1.headD 0].length) := by
        simp only [List.length_singleton]; rcases hio with h | h <;> omega
      simp only [iwA, aread_apply]
      rw [hgetw i, ite_eq_right hne, hg1.iwGet i hi]
    · have hrl' : rl.toNat = (rl - 1).toNat + 1 := by rw [hrl1]; omega
      rw [hrl']
      refine PtrsL.cons_intro (q := r1.headD 0) ?_ ?_ (by rw [← hd11]; exact hys)
      · rw [hf5 dst.toNat (by rw [htw]; have := hg1.iw; omega) (by omega)]
        simp only [iwA, aread_apply]
        rw [hgetw]; simp
      · have hm1 := hg1.iw
        refine ((hst1.agree (m' := m1.set64 IW dst (r1.headD 0)) (by rw [htw]; exact Nat.le_refl _)
          fun i hi hit => ?_).agree (m' := m5) (by rw [htw] at ht5; exact ht5)
          fun i hi hit => ?_).toAt
        · simp only [iwA, aread_apply]
          rw [hgetw i, ite_eq_right (by simp only [List.length_singleton]; omega)]
        · exact hf5 i hit (by rw [hd11, hrl1]; omega)

/-- A `Sim` that also records the twin's run. -/
theorem Sim.withRun {β α : Type} {mo : Option (β × Mem)} {op : AM α} {a : AState}
    {Q : β → α → Mem → AState → Prop} (h : Sim mo op a Q) :
    Sim mo op a (fun r x m a' => op.run a = .ok (x, a') ∧ Q r x m a') := by
  intro r m' e
  obtain ⟨x, a', h1, h2⟩ := h r m' e
  exact ⟨x, a', h1, h1, h2⟩

/-- The ranges' hypotheses have at most two members. -/
theorem utf8Ranges_len {n : EIdx} {a a' : AState} {rs : List (List EIdx × List EIdx)}
    (h : (utf8Ranges n).run a = .ok (rs, a')) : ∀ x ∈ rs, x.1.length ≤ 2 := by
  have h' : (utf8Ranges n) a = .ok (rs, a') := h
  unfold utf8Ranges at h'
  obtain ⟨hs, a1, g1, r1⟩ := ConRon.Bridge.AM.bind_ok h'
  obtain ⟨bs, a2, -, r2⟩ := ConRon.Bridge.AM.bind_ok r1
  obtain ⟨rfl, -⟩ := ConRon.Bridge.AM.pure_ok r2
  rw [utf8RangeHyps_eq] at g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨_, _, -, g1⟩ := ConRon.Bridge.AM.bind_ok g1
  obtain ⟨rfl, -⟩ := ConRon.Bridge.AM.pure_ok g1
  intro x hx
  have := (List.of_mem_zip hx).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h | h | h | h <;> rw [h] <;> simp

/-- **`utf8_ranges(n)` with its records' places** (`utf8Ranges_ref` and where the records lie):
the range records, their slices and the pointers' slice are fresh, at or above the call's top.
TODO (ronsync17-oflist2): the places are not in `utf8Ranges_ref`'s post (`DeclStrStmts.lean`);
they follow from its proof (every record a fresh `iw_alloc`), which should carry them. -/
theorem utf8Ranges_above (hX : StrStmtsProg p) (n : Word) :
    CallRef p "utf8_ranges" [n] (fun m s => StageR vis fe m s ∧ H n) (utf8Ranges (decE n))
      (fun m m' a' r x => StageR vis fe m' a' ∧ IWGrow m m' ∧
        PtrsL (RangeAbove (iwTop m)) m' (r.headD 0).toNat (r.tail.headD 0).toNat x ∧
        iwTop m ≤ (r.headD 0).toNat ∧ r.tail.headD 0 = 5) := by
  sorry

/-- **`of_list_steps(ofl, cx, dst)` refines `ofListSteps ofl cx out`**: the five range
statements' pointers into `IW[dst‥dst + 5)` (above `m0`'s top, below the call's), the count `5`. -/
@[refines ConRon.Arena.ofListSteps]
theorem ofListSteps_ref (hX : OfListStmtsProg p) (ofl cx dst : Word) (c : OfListCtxA) (m0 : Mem)
    (out : List (List EIdx × EIdx)) :
    CallRef p "of_list_steps" [ofl, cx, dst]
      (fun m s => StageR vis fe m s ∧ IWGrow m0 m ∧ OfListCtxR m0 cx c ∧ iwTop m0 ≤ dst.toNat ∧
        dst.toNat + 5 ≤ iwTop m)
      (ofListSteps (decE ofl) c out)
      (fun m m' a' r x => StageR vis fe m' a' ∧ IWGrow m0 m' ∧
        (∀ i, i < iwTop m → (i < dst.toNat ∨ dst.toNat + 5 ≤ i) → iwA m' i = iwA m i) ∧
        iwTop m ≤ iwTop m' ∧ r.headD 0 = 5 ∧ ∃ ys, x = out ++ ys ∧ PtrsL StmtAt m' dst.toNat 5 ys) := by
  refine CallRef.of_sim (M := fun j mm => ofListStepsW p (j + 1) mm ofl cx dst)
    (fun j s₀ => ofListSteps_specW p hX.lOfListSteps (j + 1) s₀ ofl cx dst)
    fun j m s ⟨hS, hg0, hC0, hd0, hb⟩ => ?_
  rw [ofListStepsW.arm1]; unfold ofListSteps
  have hcb := (hC0.grow hg0).bound
  obtain ⟨hn, dn⟩ := (hC0.grow hg0).rd 4 (by decide) (cx + 4) (L.toNat_add_of_lt _ _ (by
    have : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
    rw [show (4 : Word).toNat = 4 from rfl]; omega))
  refine Sim.ntB ((Sim.withRun ((utf8Ranges_above hX.toStrStmtsProg _).sim ⟨hS, hn⟩)).congr
    (by rw [decE_eq, dn]; rfl)) fun r1 rs m1 a1 ⟨hrun1, hS1, hg1, hR1, hro1, h5⟩ => ?_
  have hlen := utf8Ranges_len (by rw [decE_eq, dn] at hrun1; exact hrun1)
  have h5' : (r1.tail.headD 0).toNat = 5 := by rw [h5]; rfl
  refine Sim.ntRet ((ofListStepsGo_ref hX ofl cx c m0 (iwTop m) rs out (r1.headD 0)
    (r1.tail.headD 0) dst).sim ⟨hS1, hg0.trans hg1, hC0, hR1, hro1, hlen, hd0, by omega⟩)
    fun _ x m2 a2 _ ⟨hS2, hg2, hf2, ht2, ys, hx, hys⟩ => ?_
  simp only [List.headD_cons]
  refine ⟨hS2, hg2, fun i hi hio => ?_, Nat.le_trans hg1.iw ht2, h5, ys, hx, by rw [← h5']; exact hys⟩
  rw [hf2 i (Nat.lt_of_lt_of_le hi hg1.iw) (by rw [h5']; exact hio)]
  simp only [iwA, aread_apply]; exact hg1.iwGet i hi

/-- **`of_list_cert_stmts(ofl)` refines `ofListCertStmts`**: the empty list's statement into the
first slot of a fresh 6-slot slice, then the five range statements (`ofListSteps_ref`) into the
rest (`decStmtL`). -/
@[refines ConRon.Arena.ofListCertStmts]
theorem ofListCertStmts_ref (hX : OfListStmtsProg p) (ofl : Word) :
    CallRef p "of_list_cert_stmts" [ofl] (StageR vis fe) (ofListCertStmts (decE ofl))
      (KeepPost vis fe decStmtL) := by
  refine CallRef.of_sim (M := fun j mm => ofListCertStmtsW p (j + 1) mm ofl)
    (fun j s₀ => ofListCertStmts_specW p hX.lOfListCertStmts (j + 1) s₀ ofl) fun j m s hS => ?_
  rw [ofListCertStmtsW.arm1]; unfold ofListCertStmts
  have hM := hX.toMasterProg
  refine Sim.ntB ((ofListCtx_ref hX ofl).simG hS (.refl m)) fun r1 cxA m1 a1 ⟨hS1, hg1, hC1⟩ => ?_
  refine Sim.ntB ((byteListNil_ref hX.toByteBaseProg).simG hS1 (.refl m1))
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((utf8Valid_ref hX.toStrStmtsProg (r2.headD 0)).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 0 (r3.headD 0) hl3).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((ofBA_ref hX (r2.headD 0) (r4.headD 0)).simG ⟨hS4, hl4⟩ hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 8 pinListNil rfl).simG hS5 hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((constEZero_ref hX.toByteBaseProg (r6.headD 0)).simG ⟨hS6, hl6⟩ hg6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  obtain ⟨-, d0⟩ := (hC1.grow hg7).rd 0 (by decide) (r1.headD 0) (by simp)
  refine Sim.ntB (((mkApp_ref hM (r7.headD 0) (rdW (m7.arr64 IW) (r1.headD 0))).simG hS7 hg7).congr
    (by rw [decE_eq (rdW _ (r1.headD 0)), d0]; rfl)) fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM ofl (r8.headD 0)).simG hS8 hg8)
    fun r9 _ m9 a9 ⟨hS9, hg9, hl9, rfl⟩ => ?_
  refine Sim.ntB ((eqStr_ref hX (r9.headD 0) (r5.headD 0)).simG hS9 hg9)
    fun r10 _ m10 a10 ⟨hS10, hg10, hl10, rfl⟩ => ?_
  -- the empty list's statement
  refine (slNew1_fref p hX.lIwAlloc hX.lSlNew1 (r3.headD 0)).simB hS10.iw fun r11 m11 ⟨hrec11, hr11⟩ => ?_
  have hS11 := hrec11.2.1.stage hS10
  refine (rec3_fref p hX.lIwAlloc hX.lRec3 (r11.headD 0) (r11.tail.headD 0) (r10.headD 0)).simB
    hS11.iw fun r12 m12 hrec12 => ?_
  have hS12 := hrec12.2.1.stage hS11
  have hq11 : (r11.headD 0).toNat = iwTop m10 := by rw [hrec11.1]; rfl
  have hl11 : (r11.tail.headD 0).toNat = 1 := by rw [hr11]; rfl
  have hst0 := stmtAt_of_rec3 hrec12 hS11.iw (by have := hrec11.2.2.2.1; simp at this; omega)
    (slNew1_dec hrec11 hl3 hr11) hl10
  have hg12 : IWGrow m1 m12 := hg10.trans (hrec11.2.1.1.trans hrec12.2.1.1)
  -- the slots
  refine (iwAlloc_fref p hX.lIwAlloc 6).simB hS12.iw fun r13 m13 h13 => ?_
  obtain ⟨hq13, -, hk13, -, ht13⟩ := h13
  have hs : (r13.headD 0).toNat = iwTop m12 := by rw [hq13]; rfl
  have ht13' : iwTop m13 = iwTop m12 + 6 := ht13
  have hlt : iwTop m13 < 2 ^ 64 := UInt64.toNat_lt _
  obtain ⟨hSw, hGw, htw, hgetw⟩ := wrIW_above (ws := [r12.headD 0]) (q := r13.headD 0)
    (hk13.2 _ _ _ hS12) hk13.1 (by omega) (by simp only [List.length_singleton]; omega)
  have ew : wrIW m13 (r13.headD 0) [r12.headD 0] = m13.set64 IW (r13.headD 0) (r12.headD 0) := rfl
  rw [ew] at hSw hGw htw hgetw
  have hd1 : (r13.headD 0 + 1).toNat = (r13.headD 0).toNat + 1 := L.toNat_add_one_of_lt (by omega)
  -- the range statements
  refine Sim.ntRet ((ofListSteps_ref hX ofl (r1.headD 0) (r13.headD 0 + 1) cxA m12
    [([decI (r3.headD 0)], decI (r10.headD 0))]).sim
    ⟨hSw, hGw, hC1.grow hg12, by rw [hd1]; omega, by rw [hd1, htw]; omega⟩)
    fun r14 x m14 a14 _ ⟨hS14, hg14, hf14, ht14, h5, ys, hx, hys⟩ => ?_
  refine ⟨hS14, hg1.trans (hg12.trans hg14), ?_⟩
  rw [hx]
  simp only [decStmtL, List.getD_cons_zero, List.getD_cons_succ, List.singleton_append, h5]
  have h6 : (1 + 5 : Word).toNat = 5 + 1 := rfl
  rw [h6]
  refine PtrsL.cons_intro (q := r12.headD 0) ?_ (hst0.grow hg14) (by rw [← hd1]; exact hys)
  rw [hf14 _ (by rw [htw]; omega) (by omega)]
  simp only [iwA, aread_apply]
  rw [hgetw]; simp


/-- **`char_of_nat_cert_stmts(ofn)` refines `charOfNatCertStmts`**: the two statements' binder
types in one 5-word record, their `rec3` records in a fresh 2-slot slice (`decStmtL`). -/
@[refines ConRon.Arena.charOfNatCertStmts]
theorem charOfNatCertStmts_ref (hX : OfListStmtsProg p) (ofn : Word) :
    CallRef p "char_of_nat_cert_stmts" [ofn] (StageR vis fe) (charOfNatCertStmts (decE ofn))
      (KeepPost vis fe decStmtL) := by
  refine CallRef.of_sim (M := fun j mm => charOfNatCertStmtsW p (j + 1) mm ofn)
    (fun j s₀ => charOfNatCertStmts_specW p hX.lCharOfNatCertStmts (j + 1) s₀ ofn)
    fun j m s hS => ?_
  rw [charOfNatCertStmtsW.arm1]; unfold charOfNatCertStmts
  have hM := hX.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 1 pinNat rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 0 (r2.headD 0) hl2).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM ofn (r3.headD 0)).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((charCode_ref hX.toByteBaseProg (r4.headD 0)).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((eqAt1_ref hX.toDmProg2 (r2.headD 0) (r5.headD 0) (r3.headD 0)).simG hS5 hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((utf8Leq_ref hX.toStrStmtsProg (r3.headD 0) 55295).simG ⟨hS6, hl3⟩ hg6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  refine Sim.ntB ((utf8Geq_ref hX.toStrStmtsProg (r3.headD 0) 57344).simG ⟨hS7, hl3⟩ hg7)
    fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  refine Sim.ntB ((utf8Leq_ref hX.toStrStmtsProg (r3.headD 0) 1114111).simG ⟨hS8, hl3⟩ hg8)
    fun r9 _ m9 a9 ⟨hS9, hg9, hl9, rfl⟩ => ?_
  -- the binder types' record
  refine (iwAlloc_fref p hX.lIwAlloc 5).simB hS9.iw fun r10 m10 h10 => ?_
  have hR10 := recPost_alloc (ws := [r2.headD 0, r7.headD 0, r2.headD 0, r8.headD 0, r9.headD 0])
    rfl hS9.iw h10
  have e10 : ((((m10.set64 IW (r10.headD 0) (r2.headD 0)).set64 IW (r10.headD 0 + 1)
      (r7.headD 0)).set64 IW (r10.headD 0 + 2) (r2.headD 0)).set64 IW (r10.headD 0 + 3)
      (r8.headD 0)).set64 IW (r10.headD 0 + 4) (r9.headD 0) =
      wrIW m10 (r10.headD 0) [r2.headD 0, r7.headD 0, r2.headD 0, r8.headD 0, r9.headD 0] := by
    simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  rw [e10]
  have hS10 := hR10.2.1.2 _ _ _ hS9
  have hg10 := hR10.2.1.1
  have hA := WordsAt.of_post hR10
  have hH := allH_cons hl2 (allH_cons hl7 (allH_cons hl2 (allH_cons hl8 (allH_cons hl9 allH_nil))))
  have hq : (r10.headD 0).toNat = iwTop m9 := by rw [h10.1]; rfl
  have htop10 := hR10.2.2.2.1
  simp only [List.length_cons, List.length_nil] at htop10
  have hlt : iwTop (wrIW m10 (r10.headD 0)
      [r2.headD 0, r7.headD 0, r2.headD 0, r8.headD 0, r9.headD 0]) < 2 ^ 64 := UInt64.toNat_lt _
  have hq2 : (r10.headD 0 + 2).toNat = (r10.headD 0).toNat + 2 := L.toNat_add_of_lt _ _ (by
    rw [show (2 : Word).toNat = 2 from rfl]; omega)
  have hd1 := hA.dec (κ := .expr) hH 0 2 (by simp)
  have hd2 := hA.dec (κ := .expr) hH 2 3 (by simp)
  simp only [Nat.add_zero, List.drop_zero, List.drop_succ_cons, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil] at hd1 hd2
  -- the two statements
  refine (rec3_fref p hX.lIwAlloc hX.lRec3 (r10.headD 0) 2 (r6.headD 0)).simB hS10.iw
    fun r11 m11 hR11 => ?_
  have hst1 := stmtAt_of_rec3 hR11 hS10.iw (by rw [hq]; simp only [show (2 : Word).toNat = 2 from rfl]; omega)
    (by rw [show (2 : Word).toNat = 2 from rfl]; exact hd1) hl6
  have hS11 := hR11.2.1.stage hS10
  have hg11 := hR11.2.1.1
  refine (rec3_fref p hX.lIwAlloc hX.lRec3 (r10.headD 0 + 2) 3 (r6.headD 0)).simB hS11.iw
    fun r12 m12 hR12 => ?_
  have hst2 := stmtAt_of_rec3 hR12 hS11.iw
    (by rw [hq2, show (3 : Word).toNat = 3 from rfl]; have := hg11.iw; omega)
    (by rw [hq2, show (3 : Word).toNat = 3 from rfl, decHL_grow hg11 (by omega)]; exact hd2) hl6
  have hS12 := hR12.2.1.stage hS11
  have hg12 := hR12.2.1.1
  -- the slice of the two records
  refine (iwAlloc_fref p hX.lIwAlloc 2).simB hS12.iw fun r13 m13 h13 => ?_
  have hR13 := recPost_alloc (ws := [r11.headD 0, r12.headD 0]) rfl hS12.iw h13
  have e13 : (m13.set64 IW (r13.headD 0) (r11.headD 0)).set64 IW (r13.headD 0 + 1) (r12.headD 0) =
      wrIW m13 (r13.headD 0) [r11.headD 0, r12.headD 0] := by
    simp only [wrIW]
  rw [e13]
  exact Sim.ret ⟨hR13.2.1.2 _ _ _ hS12, hg9.trans (hg10.trans (hg11.trans (hg12.trans
    hR13.2.1.1))), stmtL_of_rec2 hR13 (hst1.grow hg12) hst2⟩

/-- **`of_list_cert_stmts_at(c, v)` refines `ofListCertStmtsAt`**: the statements at the
definition of `c`, a `StmtL` slice (`decStmtL`). -/
@[refines ConRon.Arena.ofListCertStmtsAt]
theorem ofListCertStmtsAt_ref (hX : OfListStmtsProg p) (c v : Word) :
    CallRef p "of_list_cert_stmts_at" [c, v] (fun m s => StageR vis fe m s ∧ H c ∧ H v)
      (ofListCertStmtsAt (decI c) (decE v)) (KeepPost vis fe decStmtL) := by
  refine CallRef.of_sim (M := fun j mm => ofListCertStmtsAtW p (j + 1) mm c v)
    (fun j s₀ => ofListCertStmtsAt_specW p hX.lOfListCertStmtsAt (j + 1) s₀ c v)
    fun j m s ⟨hS, hc, hv⟩ => ?_
  rw [ofListCertStmtsAtW.arm1]; unfold ofListCertStmtsAt
  refine Sim.ntB ((pinSlot_ref p hX.lPinAt 6 pinStringOfList rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  rw [decI_beq _ _ hc hl1]
  by_cases he : c = r1.headD 0
  · rw [ite_eq_left he, ite_eq_left (by simpa using he)]
    exact Sim.ntRet ((ofListCertStmts_ref hX v).simG hS1 hg1)
      fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, decStmtL_pair h3⟩
  · rw [ite_eq_right he, ite_eq_right (by simpa using he)]
    exact Sim.ntRet ((charOfNatCertStmts_ref hX v).simG hS1 hg1)
      fun _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, decStmtL_pair h3⟩

end stmts

end L.Ind
