module

public import ConAgua.Arena.DeclByteBase
public import ConAgua.Arena.DeclNatEq
public import ConAgua.Arena.DeclNatOpEq
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.DeclArmsByte
import ConAgua.L.WordOff

@[expose] public section

/-!
# `byte_op_equations` refines `byteOpEquations` (lane `ronsync17`, helper `ronsync17-byte`)

The twin's `let` prefix is interned by `byte_eq_ctx` into an 8-word `IW` record
`[x, l, i, z, sN, baNil, baCons, baL]` (`ByteCtxR`; its second half by `byte_eq_ctx_rest`, which
writes the record's words `3 ‥ 7` after its calls, so its post counts the pool's growth from the
memory before the record's allocation), then each operation's recurrences are an arm
(`byte_eqs_size`, `byte_eqs_get`, `byte_eqs_of_nat`) returning an equation list (`EqL`,
`DeclNatEq.lean`). The twin is restated in the same shape (`byteOpEquations_split`).
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-! ## The twin in the L function's shape -/

/-- The twin's `let` prefix: `x, l, i, z, sN, baNil, baCons, baL`. -/
abbrev ByteCtxT := EIdx × EIdx × EIdx × EIdx × NIdx × EIdx × EIdx × EIdx

/-- The prefix's second half (`byte_eq_ctx_rest`). -/
def byteEqCtxRestT (x l : EIdx) : AM (EIdx × NIdx × EIdx × EIdx × EIdx) := do
  let zn ← pinNatZero
  let z ← constE zn
  let sN ← pinNatSucc
  let nilE ← byteListNil
  let baNil ← byteArrayOfList nilE
  let consE ← byteListCons x l
  let baCons ← byteArrayOfList consE
  let baL ← byteArrayOfList l
  pure (z, sN, baNil, baCons, baL)

/-- The prefix (`byte_eq_ctx`). -/
def byteEqCtxT (d : Nat) : AM ByteCtxT := do
  let un ← pinUInt8
  let uc ← constE un
  let x ← internE (.fvar d uc)
  let ln ← pinList
  let lc ← constEZero ln
  let lty ← internE (.app lc uc)
  let l ← internE (.fvar (d + 1) lty)
  let nn ← pinNat
  let natTy ← constE nn
  let i ← internE (.fvar (d + 2) natTy)
  let r ← byteEqCtxRestT x l
  pure (x, l, i, r)

/-- `ByteArray.size`'s arm (`byte_eqs_size`). -/
def byteEqsSizeT (c : NIdx) (cx : ByteCtxT) : AM (List (EIdx × EIdx)) := do
  let l1 ← natAp1 c cx.2.2.2.2.2.1
  let l2 ← natAp1 c cx.2.2.2.2.2.2.1
  let inner ← natAp1 c cx.2.2.2.2.2.2.2
  let r2 ← natAp1 cx.2.2.2.2.1 inner
  pure [(l1, cx.2.2.2.1), (l2, r2)]

/-- `ByteArray.getAsNat!`'s arm (`byte_eqs_get`). -/
def byteEqsGetT (c : NIdx) (cx : ByteCtxT) : AM (List (EIdx × EIdx)) := do
  let l1 ← natAp2 c cx.2.2.2.2.2.1 cx.2.2.1
  let si ← natAp1 cx.2.2.2.2.1 cx.2.2.1
  let l2 ← natAp2 c cx.2.2.2.2.2.2.1 si
  let r2 ← natAp2 c cx.2.2.2.2.2.2.2 cx.2.2.1
  let l3 ← natAp2 c cx.2.2.2.2.2.2.1 cx.2.2.2.1
  let r3 ← byteNat cx.1
  pure [(l1, cx.2.2.2.1), (l2, r2), (l3, r3)]

/-- `UInt8.ofNat`'s arm (`byte_eqs_of_nat`). -/
def byteEqsOfNatT (c : NIdx) (cx : ByteCtxT) : AM (List (EIdx × EIdx)) := do
  let oi ← natAp1 c cx.2.2.1
  let l1 ← byteNat oi
  let k ← internE (.lit (.natVal 256))
  let mo ← natModName
  let r1 ← natAp2 mo cx.2.2.1 k
  pure [(l1, r1)]

/-- The dispatch after the prefix. -/
def byteEqTailT (c : NIdx) (cx : ByteCtxT) : AM (List (EIdx × EIdx)) := do
  let sz ← pinByteArraySize
  let gt ← pinByteArrayGetAsNat
  let on ← pinUInt8OfNat
  if c == sz then byteEqsSizeT c cx
  else if c == gt then byteEqsGetT c cx
  else if c == on then byteEqsOfNatT c cx
  else pure []

theorem byteOpEquations_split (d : Nat) (c : NIdx) :
    byteOpEquations d c = (byteEqCtxT d >>= byteEqTailT c) := by
  simp only [byteOpEquations, byteEqCtxT, byteEqCtxRestT, byteEqTailT, byteEqsSizeT, byteEqsGetT,
    byteEqsOfNatT, bind_assoc, pure_bind]

/-! ## The context record -/

/-- The words of a context, in `byte_eq_ctx`'s layout. -/
def bwords (c : ByteCtxT) : List Word :=
  [c.1.word.toUInt64, c.2.1.word.toUInt64, c.2.2.1.word.toUInt64, c.2.2.2.1.word.toUInt64,
   c.2.2.2.2.1.word.toUInt64, c.2.2.2.2.2.1.word.toUInt64, c.2.2.2.2.2.2.1.word.toUInt64,
   c.2.2.2.2.2.2.2.word.toUInt64]

/-- The context the words `ws` hold. -/
def bctxOf (ws : List Word) : ByteCtxT :=
  (decE (ws.getD 0 0), decE (ws.getD 1 0), decE (ws.getD 2 0), decE (ws.getD 3 0),
   decI (ws.getD 4 0), decE (ws.getD 5 0), decE (ws.getD 6 0), decE (ws.getD 7 0))

theorem decE_eq_decI (w : Word) : decE w = decI w := rfl

theorem decE_word (x : EIdx) : decE x.word.toUInt64 = x := decI_word x

theorem decE_word_self (w : Word) (hw : H w) : (decE w).word.toUInt64 = w := decI_word_self w hw

theorem bctxOf_bwords (c : ByteCtxT) : bctxOf (bwords c) = c := by
  obtain ⟨x, l, i, z, s, b1, b2, b3⟩ := c
  simp only [bctxOf, bwords, List.getD_cons_zero, List.getD_cons_succ, decE_word, decI_word]

theorem bwords_dec (w0 w1 w2 w3 w4 w5 w6 w7 : Word) (h0 : H w0) (h1 : H w1) (h2 : H w2)
    (h3 : H w3) (h4 : H w4) (h5 : H w5) (h6 : H w6) (h7 : H w7) :
    bwords (decI w0, decI w1, decI w2, decI w3, decI w4, decI w5, decI w6, decI w7) =
      [w0, w1, w2, w3, w4, w5, w6, w7] := by
  simp only [bwords, decI_word_self _ h0, decI_word_self _ h1, decI_word_self _ h2,
    decI_word_self _ h3, decI_word_self _ h4, decI_word_self _ h5, decI_word_self _ h6,
    decI_word_self _ h7]

/-- **The context record**: `IW[cx ‥ cx + 7]` holds the eight handle words `ws`, below the pool's
top. -/
def ByteCtxR (m : Mem) (cx : Word) (ws : List Word) : Prop :=
  ws.length = 8 ∧ (∀ k < 8, H (ws.getD k 0)) ∧ cx.toNat + 8 ≤ iwTop m ∧
    ∀ j < 8, iwA m (cx.toNat + j) = ws[j]?

theorem bwords_H (c : ByteCtxT) : ∀ k < 8, H ((bwords c).getD k 0) := by
  intro k hk
  obtain ⟨x, l, i, z, s, b1, b2, b3⟩ := c
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact idx_word_lt32 _

theorem ByteCtxR.grow {m m' : Mem} {cx : Word} {ws : List Word} (h : ByteCtxR m cx ws)
    (hg : IWGrow m m') : ByteCtxR m' cx ws := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, h1, Nat.le_trans h2 hg.iw, fun j hj => ?_⟩
  simp only [iwA, aread_apply]
  rw [hg.iwGet _ (by omega)]
  exact h3 j hj

/-- A word of the record, read at any later memory. -/
theorem ByteCtxR.rdG {m m' : Mem} {cx : Word} {ws : List Word} (h : ByteCtxR m cx ws)
    (hg : IWGrow m m') (k : Word) (hk : k.toNat < 8) :
    rdW (m'.arr64 IW) (cx + k) = ws.getD k.toNat 0 := by
  obtain ⟨h0, -, h2, h3⟩ := h
  have ht : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  have hx : (cx + k).toNat = cx.toNat + k.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have := h3 k.toNat hk
  simp only [iwA, aread_apply] at this
  rw [rdW_iw_grow hg (by rw [hx]; omega)]
  simp only [rdW, hx, this]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k.toNat < ws.length by omega)]

/-! ## A record write above an earlier top -/

/-- **A write of `IW` at or above `m0`'s top, below `m`'s**, keeps the stage relation and the
growth from `m0`. -/
theorem wrIW_above {vis : Word} {fe : IFEnv} {m0 m : Mem} {a : AState} {q : Word}
    {ws : List Word} (hS : StageR vis fe m a) (hg : IWGrow m0 m) (hq : iwTop m0 ≤ q.toNat)
    (hb : q.toNat + ws.length ≤ iwTop m) :
    StageR vis fe (wrIW m q ws) a ∧ IWGrow m0 (wrIW m q ws) ∧ iwTop (wrIW m q ws) = iwTop m ∧
      ∀ i, ((wrIW m q ws).arr64 IW)[i]? =
        if q.toNat ≤ i ∧ i < q.toNat + ws.length then ws[i - q.toNat]? else (m.arr64 IW)[i]? := by
  have hf := wrIW_frame ws m q
  have hI := hS.iw
  have hctl : (wrIW m q ws).arr64 CTL = m.arr64 CTL := wrIW_arr_ne _ _ _ _ (by decide)
  have hE : (wrIW m q ws).arr64 EREC = m.arr64 EREC := wrIW_arr_ne _ _ _ _ (by decide)
  have hE1 : (wrIW m q ws).arr64 (tier1 EREC) = m.arr64 (tier1 EREC) := wrIW_arr_ne _ _ _ _ (by decide)
  have htop : iwTop (wrIW m q ws) = iwTop m := by simp only [iwTop, hctl]
  have hget : ∀ i, ((wrIW m q ws).arr64 IW)[i]? =
      if q.toNat ≤ i ∧ i < q.toNat + ws.length then ws[i - q.toNat]? else (m.arr64 IW)[i]? :=
    fun i => wrIW_get ws m q i (by have := hI.iw; omega) hI.iwSize
  refine ⟨⟨CheckR.frame_iw hf hS.check, IWOK.of_iw hf hI (by rw [htop, wrIW_size]; exact hI.iw)⟩,
    ⟨by rw [htop]; exact hg.iw, by simp only [erTop, hctl]; exact hg.er, fun i hi => ?_,
      fun i hi => by rw [hE]; exact hg.erGet i hi, by simp only [erecTop1, hctl]; exact hg.er1,
      fun i hi => by rw [hE1]; exact hg.er1Get i hi⟩, htop, hget⟩
  rw [hget i, ite_eq_right (by omega)]
  exact hg.iwGet i hi

section eqs
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- The lookups of the recurrences' functions. -/
structure ByteEqProg (p : Prog) : Prop extends NatEqProg p, ByteBaseProg p where
  lByteEqCtxRest : p.lookup "byte_eq_ctx_rest" = some byteEqCtxRest
  lByteEqCtx : p.lookup "byte_eq_ctx" = some byteEqCtx
  lByteEqsSize : p.lookup "byte_eqs_size" = some byteEqsSize
  lByteEqsGet : p.lookup "byte_eqs_get" = some byteEqsGet
  lByteEqsOfNat : p.lookup "byte_eqs_of_nat" = some byteEqsOfNat
  lByteOpEquations : p.lookup "byte_op_equations" = some byteOpEquationsL

/-! ## `byte_eq_ctx_rest`, `byte_eq_ctx` -/

/-- **`byte_eq_ctx_rest` is its model `byteEqCtxRestW`** (generated). -/
l_model byteEqCtxRest_specW (p : Prog) (hp : p.lookup "byte_eq_ctx_rest" = some byteEqCtxRest)
  fns [hp ↦ byteEqCtxRestW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "byte_list_nil",
    callW_spec p n "byte_array_of_list", callW_spec p n "byte_list_cons"]
  grind [arena_grind] bind ntBW

/-- A word of `IW` below the top, read at a later memory. -/
theorem rdW_of_iwA {m m' : Mem} {i : Word} {w : Word} (hg : IWGrow m m') (hi : i.toNat < iwTop m)
    (h : iwA m i.toNat = some w) : rdW (m'.arr64 IW) i = w := by
  rw [rdW_iw_grow hg hi]
  simp only [iwA, aread_apply] at h
  simp [rdW, h]

theorem byteEqCtxRest_ref (hN : ByteEqProg p) (m0 : Mem) (q xw lw iw : Word) :
    CallRef p "byte_eq_ctx_rest" [q]
      (fun m a => StageR vis fe m a ∧ IWGrow m0 m ∧ iwTop m0 = q.toNat ∧ q.toNat + 8 ≤ iwTop m ∧
        iwA m q.toNat = some xw ∧ iwA m (q.toNat + 1) = some lw ∧ iwA m (q.toNat + 2) = some iw ∧
        H xw ∧ H lw ∧ H iw)
      (byteEqCtxRestT (decE xw) (decE lw))
      (fun _ m' a' _ v => StageR vis fe m' a' ∧ IWGrow m0 m' ∧
        ByteCtxR m' q (bwords (decE xw, decE lw, decE iw, v))) := by
  refine CallRef.of_sim (M := fun k mm => byteEqCtxRestW p (k + 1) mm q)
    (fun k s₀ => byteEqCtxRest_specW p hN.lByteEqCtxRest (k + 1) s₀ q)
    fun k m a ⟨hS, hg0, hq0, hq8, ex, el, ei, hx, hl, hi⟩ => ?_
  rw [byteEqCtxRestW.arm1]; unfold byteEqCtxRestT
  have hM := hN.toMasterProg
  have hB := hN.toByteBaseProg
  have hq1 : (q + 1).toNat = q.toNat + 1 := by
    rw [UInt64.toNat_add]; have := (rdW (m.arr64 CTL) 200).toNat_lt; simp [iwTop] at hq8; simp; omega
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 2 pinNatZero rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r1.headD 0)).sim ⟨hS1, hl1⟩)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 3 pinNatSucc rfl).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((byteListNil_ref hB).sim hS3) fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((byteArrayOfList_ref hB (r4.headD 0)).sim hS4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  have g5 : IWGrow m m5 := hg1.trans (hg2.trans (hg3.trans (hg4.trans hg5)))
  rw [rdW_of_iwA g5 (by omega) ex, rdW_of_iwA g5 (by rw [hq1]; omega) (by rw [hq1]; exact el)]
  refine Sim.ntB ((byteListCons_ref hB xw lw).sim hS5) fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((byteArrayOfList_ref hB (r6.headD 0)).sim hS6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  have g7 : IWGrow m m7 := g5.trans (hg6.trans hg7)
  rw [rdW_of_iwA g7 (by rw [hq1]; omega) (by rw [hq1]; exact el)]
  refine Sim.ntB ((byteArrayOfList_ref hB lw).sim hS7) fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  have g8 : IWGrow m m8 := g7.trans hg8
  have echain : ((((m8.set64 IW (q + 3) (r2.headD 0)).set64 IW (q + 4) (r3.headD 0)).set64 IW (q + 5)
      (r5.headD 0)).set64 IW (q + 6) (r7.headD 0)).set64 IW (q + 7) (r8.headD 0) =
      wrIW m8 (q + 3) [r2.headD 0, r3.headD 0, r5.headD 0, r7.headD 0, r8.headD 0] := by
    simp [wrIW, UInt64.add_assoc]
  rw [echain]
  have hq3 : (q + 3).toNat = q.toNat + 3 := by
    rw [UInt64.toNat_add]; have := (rdW (m.arr64 CTL) 200).toNat_lt; simp [iwTop] at hq8; simp; omega
  obtain ⟨hSw, hgw, -, hgetw⟩ := wrIW_above (ws := [r2.headD 0, r3.headD 0, r5.headD 0, r7.headD 0,
    r8.headD 0]) hS8 (hg0.trans g8) (by rw [hq3]; omega) (by rw [hq3]; have := g8.iw; simp; omega)
  refine Sim.ret ⟨hSw, hgw, ?_⟩
  simp only [decE_eq_decI]
  rw [bwords_dec _ _ _ _ _ _ _ _ hx hl hi hl2 hl3 hl5 hl7 hl8]
  have htw : q.toNat + 8 ≤ iwTop (wrIW m8 (q + 3) [r2.headD 0, r3.headD 0, r5.headD 0, r7.headD 0,
      r8.headD 0]) := by
    have := g8.iw
    simp only [iwTop, wrIW_arr_ne _ _ _ _ (by decide : (CTL : TieredArray) ≠ ↑IW)] at this ⊢
    simp only [iwTop] at hq8
    omega
  refine ⟨rfl, fun k hk => ?_, htw, fun j hj => ?_⟩
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · simp only [iwA, aread_apply, hgetw, hq3]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ite_eq_right (by omega), g8.iwGet _ (by omega)]
      simpa [iwA] using ex
    · rw [ite_eq_right (by omega), g8.iwGet _ (by omega)]
      simpa [iwA] using el
    · rw [ite_eq_right (by omega), g8.iwGet _ (by omega)]
      simpa [iwA] using ei
    all_goals (rw [ite_eq_left (by simp <;> omega)]; simp)

/-- **`byte_eq_ctx` is its model `byteEqCtxW`** (generated). -/
l_model byteEqCtx_specW (p : Prog) (hp : p.lookup "byte_eq_ctx" = some byteEqCtx)
  fns [hp ↦ byteEqCtxW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "intern_fvar",
    callW_spec p n "const_e_zero", callW_spec p n "mk_app", callW_spec p n "iw_alloc",
    callW_spec p n "byte_eq_ctx_rest"]
  grind [arena_grind] bind ntBW

/-- The post of `byte_eq_ctx`: the context record at the result. -/
def decBCtx (m : Mem) (r : List Word) (c : ByteCtxT) : Prop := ByteCtxR m (r.headD 0) (bwords c)

theorem byteEqCtx_ref (hN : ByteEqProg p) (d : Word) :
    CallRef p "byte_eq_ctx" [d] (fun m a => StageR vis fe m a ∧ H d) (byteEqCtxT d.toNat)
      (KeepPost vis fe decBCtx) := by
  refine CallRef.of_sim (M := fun k mm => byteEqCtxW p (k + 1) mm d)
    (fun k s₀ => byteEqCtx_specW p hN.lByteEqCtx (k + 1) s₀ d) fun k m a ⟨hS, hd⟩ => ?_
  rw [byteEqCtxW.arm1]; unfold byteEqCtxT
  have hM := hN.toMasterProg
  have hB := hN.toByteBaseProg
  have hd1 : (d + 1).toNat = d.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hd2 : (d + 2).toNat = d.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  rw [← hd1, ← hd2]
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 59 pinUInt8 rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r1.headD 0)).sim ⟨hS1, hl1⟩)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM d (r2.headD 0) hl2).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 7 pinList rfl).sim hS3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((constEZero_ref hB (r4.headD 0)).sim ⟨hS4, hl4⟩)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM (r5.headD 0) (r2.headD 0)).sim hS5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM (d + 1) (r6.headD 0) hl6).sim hS6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 1 pinNat rfl).sim hS7)
    fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r8.headD 0)).sim ⟨hS8, hl8⟩)
    fun r9 _ m9 a9 ⟨hS9, hg9, hl9, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM (d + 2) (r9.headD 0) hl9).sim hS9)
    fun r10 _ m10 a10 ⟨hS10, hg10, hl10, rfl⟩ => ?_
  have g10 : IWGrow m m10 := hg1.trans (hg2.trans (hg3.trans (hg4.trans (hg5.trans (hg6.trans
    (hg7.trans (hg8.trans (hg9.trans hg10))))))))
  refine (iwAlloc_fref p hN.lIwAlloc 8).simB hS10.iw fun rq mq ⟨hq0, hmq, hK, hroom, htop⟩ => ?_
  subst hmq
  have hSq := hK.stage hS10
  have hq' : (rq.headD 0).toNat = iwTop m10 := by rw [hq0]; rfl
  have echain : (((allocMem m10 8).set64 IW (rq.headD 0) (r3.headD 0)).set64 IW (rq.headD 0 + 1)
      (r7.headD 0)).set64 IW (rq.headD 0 + 2) (r10.headD 0) =
      wrIW (allocMem m10 8) (rq.headD 0) [r3.headD 0, r7.headD 0, r10.headD 0] := by
    simp [wrIW, UInt64.add_assoc]
  rw [echain]
  obtain ⟨hSw, hgw, htw, hgetw⟩ := wrIW_above (ws := [r3.headD 0, r7.headD 0, r10.headD 0]) hSq hK.1
    (by rw [hq']; exact Nat.le_refl _) (by rw [hq', htop]; simp)
  have hw8 : (rq.headD 0).toNat + 8 ≤ iwTop (wrIW (allocMem m10 8) (rq.headD 0)
      [r3.headD 0, r7.headD 0, r10.headD 0]) := by rw [htw, htop, hq']; exact Nat.le_refl _
  have hwj : ∀ j < 3, iwA (wrIW (allocMem m10 8) (rq.headD 0) [r3.headD 0, r7.headD 0, r10.headD 0])
      ((rq.headD 0).toNat + j) = [r3.headD 0, r7.headD 0, r10.headD 0][j]? := by
    intro j hj
    simp only [iwA, aread_apply, hgetw]
    rw [ite_eq_left (by simp; omega)]; simp
  refine Sim.ntB ((byteEqCtxRest_ref hN m10 (rq.headD 0) (r3.headD 0) (r7.headD 0) (r10.headD 0)).sim
    ⟨hSw, hgw, hq'.symm, hw8, by simpa using hwj 0 (by decide), by simpa using hwj 1 (by decide),
      by simpa using hwj 2 (by decide), hl3, hl7, hl10⟩)
    fun r12 v m12 a12 ⟨hS12, hg12, hR12⟩ => ?_
  exact Sim.ret ⟨hS12, g10.trans hg12, hR12⟩

/-! ## The arms -/

/-- **`byte_eqs_size` is its model `byteEqsSizeW`** (generated). -/
l_model byteEqsSize_specW (p : Prog) (hp : p.lookup "byte_eqs_size" = some byteEqsSize)
  fns [hp ↦ byteEqsSizeW list]
  specs [callW_spec p n "nat_ap1", callW_spec p n "nat_eq_list2"]
  grind [arena_grind] bind ntBW

theorem byteEqsSize_ref (hN : ByteEqProg p) (c cx : Word) (ws : List Word) :
    CallRef p "byte_eqs_size" [c, cx] (fun m a => StageR vis fe m a ∧ H c ∧ ByteCtxR m cx ws)
      (byteEqsSizeT (decI c) (bctxOf ws)) (KeepPost vis fe decEqRL) := by
  refine CallRef.of_sim (M := fun k mm => byteEqsSizeW p (k + 1) mm c cx)
    (fun k s₀ => byteEqsSize_specW p hN.lByteEqsSize (k + 1) s₀ c cx) fun k m a ⟨hS, hc, hR⟩ => ?_
  rw [byteEqsSizeW.arm1]; unfold byteEqsSizeT bctxOf; dsimp only
  have hE := hN.toNatEqProg
  have hH := hR.2.1
  rw [hR.rdG (.refl m) 5 (by decide)]
  refine Sim.ntB ((natAp1_ref hE c (ws.getD 5 0)).sim ⟨hS, hc, hH 5 (by decide)⟩)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  rw [hR.rdG hg1 6 (by decide)]
  refine Sim.ntB ((natAp1_ref hE c (ws.getD 6 0)).sim ⟨hS1, hc, hH 6 (by decide)⟩)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  rw [hR.rdG (hg1.trans hg2) 7 (by decide)]
  refine Sim.ntB ((natAp1_ref hE c (ws.getD 7 0)).sim ⟨hS2, hc, hH 7 (by decide)⟩)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  rw [hR.rdG (hg1.trans (hg2.trans hg3)) 4 (by decide)]
  refine Sim.ntB ((natAp1_ref hE (ws.getD 4 0) (r3.headD 0)).sim ⟨hS3, hH 4 (by decide), hl3⟩)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  have g4 : IWGrow m m4 := hg1.trans (hg2.trans (hg3.trans hg4))
  rw [hR.rdG g4 3 (by decide)]
  exact Sim.ntRet ((natEqList2_ref hE (r1.headD 0) (ws.getD 3 0) (r2.headD 0) (r4.headD 0)).sim
      ⟨hS4, hl1, hH 3 (by decide), hl2, hl4⟩)
    fun _ _ _ _ e ⟨hSl, hgl, hdl⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
      exact ⟨hSl, g4.trans hgl, eqL_retag hdl rfl⟩

/-- **`byte_eqs_get` is its model `byteEqsGetW`** (generated). -/
l_model byteEqsGet_specW (p : Prog) (hp : p.lookup "byte_eqs_get" = some byteEqsGet)
  fns [hp ↦ byteEqsGetW list]
  specs [callW_spec p n "nat_ap1", callW_spec p n "nat_ap2", callW_spec p n "byte_nat",
    callW_spec p n "nat_eq_list3"]
  grind [arena_grind] bind ntBW

theorem byteEqsGet_ref (hN : ByteEqProg p) (c cx : Word) (ws : List Word) :
    CallRef p "byte_eqs_get" [c, cx] (fun m a => StageR vis fe m a ∧ H c ∧ ByteCtxR m cx ws)
      (byteEqsGetT (decI c) (bctxOf ws)) (KeepPost vis fe decEqRL) := by
  refine CallRef.of_sim (M := fun k mm => byteEqsGetW p (k + 1) mm c cx)
    (fun k s₀ => byteEqsGet_specW p hN.lByteEqsGet (k + 1) s₀ c cx) fun k m a ⟨hS, hc, hR⟩ => ?_
  rw [byteEqsGetW.arm1]; unfold byteEqsGetT bctxOf; dsimp only
  have hE := hN.toNatEqProg
  have hH := hR.2.1
  rw [hR.rdG (.refl m) 5 (by decide), hR.rdG (.refl m) 2 (by decide)]
  refine Sim.ntB ((natAp2_ref hE c (ws.getD 5 0) (ws.getD 2 0)).sim
      ⟨hS, hc, hH 5 (by decide), hH 2 (by decide)⟩)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  rw [hR.rdG hg1 4 (by decide), hR.rdG hg1 2 (by decide)]
  refine Sim.ntB ((natAp1_ref hE (ws.getD 4 0) (ws.getD 2 0)).sim
      ⟨hS1, hH 4 (by decide), hH 2 (by decide)⟩)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  have g2 : IWGrow m m2 := hg1.trans hg2
  rw [hR.rdG g2 6 (by decide)]
  refine Sim.ntB ((natAp2_ref hE c (ws.getD 6 0) (r2.headD 0)).sim ⟨hS2, hc, hH 6 (by decide), hl2⟩)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  have g3 : IWGrow m m3 := g2.trans hg3
  rw [hR.rdG g3 7 (by decide), hR.rdG g3 2 (by decide)]
  refine Sim.ntB ((natAp2_ref hE c (ws.getD 7 0) (ws.getD 2 0)).sim
      ⟨hS3, hc, hH 7 (by decide), hH 2 (by decide)⟩)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  have g4 : IWGrow m m4 := g3.trans hg4
  rw [hR.rdG g4 6 (by decide), hR.rdG g4 3 (by decide)]
  refine Sim.ntB ((natAp2_ref hE c (ws.getD 6 0) (ws.getD 3 0)).sim
      ⟨hS4, hc, hH 6 (by decide), hH 3 (by decide)⟩)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  have g5 : IWGrow m m5 := g4.trans hg5
  rw [show rdW (m5.arr64 IW) cx = ws.getD 0 0 by simpa using hR.rdG g5 0 (by decide)]
  refine Sim.ntB ((byteNat_ref hN.toByteBaseProg (ws.getD 0 0)).sim hS5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  have g6 : IWGrow m m6 := g5.trans hg6
  rw [hR.rdG g6 3 (by decide)]
  exact Sim.ntRet ((natEqList3_ref hE (r1.headD 0) (ws.getD 3 0) (r3.headD 0) (r4.headD 0)
      (r5.headD 0) (r6.headD 0)).sim ⟨hS6, hl1, hH 3 (by decide), hl3, hl4, hl5, hl6⟩)
    fun _ _ _ _ e ⟨hSl, hgl, hdl⟩ => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj e)
      exact ⟨hSl, g6.trans hgl, eqL_retag hdl rfl⟩

/-- **`byte_eqs_of_nat` is its model `byteEqsOfNatW`** (generated). -/
l_model byteEqsOfNat_specW (p : Prog) (hp : p.lookup "byte_eqs_of_nat" = some byteEqsOfNat)
  fns [hp ↦ byteEqsOfNatW list]
  specs [callW_spec p n "nat_ap1", callW_spec p n "nat_ap2", callW_spec p n "byte_nat",
    callW_spec p n "rom_lit", callW_spec p n "pin_at", callW_spec p n "rec2", callW_spec p n "sl_new1"]
  grind [arena_grind] bind ntBW

/-- A one-record equation list: the record's pointer in a fresh one-word slice. -/
theorem eqL_one {m m1 : Mem} {r : List Word} {w : Word} {ps : List (EIdx × EIdx)}
    (hR : RecsAt m [w] ps) (hP : RecPost m m1 r [w]) : EqL m1 (r.headD 0).toNat 1 ps := by
  obtain ⟨hq, hK, -, htop, hget⟩ := hP
  have hq' : (r.headD 0).toNat = iwTop m := by rw [hq]; rfl
  have hl := hR.1
  refine ⟨by rw [hq', htop]; simp, by simpa using hl.symm, fun j hj => ?_⟩
  have hj0 : j = 0 := by simp at hl; omega
  subst hj0
  obtain ⟨x, y, hxy, hx, hy, hp⟩ := hR.2 0 (by simp)
  refine ⟨w, x, y, ?_, hxy.grow hK.1, hx, hy, (List.getElem?_eq_some_iff.mp hp).2⟩
  have := hget 0 (by simp)
  simp only [iwA, aread_apply, hq', Nat.add_zero]
  simpa using this

theorem byteEqsOfNat_ref (hN : ByteEqProg p) (c cx : Word) (ws : List Word) :
    CallRef p "byte_eqs_of_nat" [c, cx] (fun m a => StageR vis fe m a ∧ H c ∧ ByteCtxR m cx ws)
      (byteEqsOfNatT (decI c) (bctxOf ws)) (KeepPost vis fe decEqRL) := by
  refine CallRef.of_sim (M := fun k mm => byteEqsOfNatW p (k + 1) mm c cx)
    (fun k s₀ => byteEqsOfNat_specW p hN.lByteEqsOfNat (k + 1) s₀ c cx) fun k m a ⟨hS, hc, hR⟩ => ?_
  rw [byteEqsOfNatW.arm1]; unfold byteEqsOfNatT bctxOf; dsimp only
  have hE := hN.toNatEqProg
  have hB := hN.toByteBaseProg
  have hH := hR.2.1
  rw [hR.rdG (.refl m) 2 (by decide)]
  refine Sim.ntB ((natAp1_ref hE c (ws.getD 2 0)).sim ⟨hS, hc, hH 2 (by decide)⟩)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((byteNat_ref hB (r1.headD 0)).sim hS1) fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((romLit_ref hB 256).sim hS2) fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hB.lPinAt 22 natModName rfl).sim hS3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  have g4 : IWGrow m m4 := hg1.trans (hg2.trans (hg3.trans hg4))
  rw [hR.rdG g4 2 (by decide)]
  refine Sim.ntB ((natAp2_ref hE (r4.headD 0) (ws.getD 2 0) (r3.headD 0)).sim
      ⟨hS4, hl4, hH 2 (by decide), hl3⟩)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine recs_step hE hS5 (.refl m5) (.nil m5) hl2 hl5 fun r6 m6 hS6 hG6 hR6 => ?_
  refine (slNew1_fref p hE.lIwAlloc hE.lSlNew1 (r6.headD 0)).simB hS6.iw fun r7 m7 ⟨hrec, hr7⟩ => ?_
  refine Sim.ret ⟨hrec.2.1.stage hS6, (g4.trans hg5).trans (hG6.trans hrec.2.1.1), ?_⟩
  simp only [List.nil_append, decE_eq_decI] at hR6
  exact eqL_one hR6 hrec

/-! ## `byte_op_equations` -/

/-- **`byte_op_equations` is its model `byteOpEquationsW`** (generated). -/
l_model byteOpEquations_specW (p : Prog) (hp : p.lookup "byte_op_equations" = some byteOpEquationsL)
  fns [hp ↦ byteOpEquationsW list]
  specs [callW_spec p n "byte_eq_ctx", callW_spec p n "pin_at", callW_spec p n "byte_eqs_size",
    callW_spec p n "byte_eqs_get", callW_spec p n "byte_eqs_of_nat"]
  grind [arena_grind] bind ntBW

@[refines ConRon.Arena.byteOpEquations]
theorem byteOpEquations_ref (hN : ByteEqProg p) (d c : Word) :
    CallRef p "byte_op_equations" [d, c] (fun m a => StageR vis fe m a ∧ H d ∧ H c)
      (byteOpEquations d.toNat (decI c)) (KeepPost vis fe decEqRL) := by
  refine CallRef.of_sim (M := fun k mm => byteOpEquationsW p (k + 1) mm d c)
    (fun k s₀ => byteOpEquations_specW p hN.lByteOpEquations (k + 1) s₀ d c)
    fun k m a ⟨hS, hd, hc⟩ => ?_
  rw [byteOpEquationsW.arm1, byteOpEquations_split]
  have hM := hN.toMasterProg
  refine Sim.ntB ((byteEqCtx_ref hN d).sim ⟨hS, hd⟩) fun r1 bc m1 a1 ⟨hS1, hg1, hR1⟩ => ?_
  unfold byteEqTailT
  rw [← bctxOf_bwords bc]
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 64 pinByteArraySize rfl).sim hS1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 65 pinByteArrayGetAsNat rfl).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 60 pinUInt8OfNat rfl).sim hS3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  have g1 : IWGrow m m1 := hg1
  have g4 : IWGrow m1 m4 := hg2.trans (hg3.trans hg4)
  have hR4 : ByteCtxR m4 (r1.headD 0) (bwords bc) :=
    (show ByteCtxR m1 (r1.headD 0) (bwords bc) from hR1).grow g4
  have post : ∀ r x m' a', KeepPost vis fe decEqRL m4 m' a' r x →
      KeepPost vis fe decEqRL m m' a' r x := fun _ _ _ _ ⟨h1, h2, h3⟩ =>
    ⟨h1, (g1.trans g4).trans h2, h3⟩
  refine Sim.iteH hc hl2 (fun _ => ((byteEqsSize_ref hN c (r1.headD 0) (bwords bc)).simPairE
    ⟨hS4, hc, hR4⟩).mono fun _ _ _ _ h => post _ _ _ _ h) fun _ => ?_
  refine Sim.iteH hc hl3 (fun _ => ((byteEqsGet_ref hN c (r1.headD 0) (bwords bc)).simPairE
    ⟨hS4, hc, hR4⟩).mono fun _ _ _ _ h => post _ _ _ _ h) fun _ => ?_
  refine Sim.iteH hc hl4 (fun _ => ((byteEqsOfNat_ref hN c (r1.headD 0) (bwords bc)).simPairE
    ⟨hS4, hc, hR4⟩).mono fun _ _ _ _ h => post _ _ _ _ h) fun _ => ?_
  exact Sim.ret ⟨hS4, g1.trans g4, by simp [decEqRL, EqL]⟩

end eqs

end L.Ind
