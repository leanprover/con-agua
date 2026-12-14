module

import ConAgua.Front.IndInstallRefine4
import ConAgua.Front.IndApplyRefine5
import ConAgua.Front.IndInstallRefine3
public import Std.Tactic.BVDecide.Normalize.Prop
import ConAgua.Front.ApplyDeclRefine
import ConAgua.Front.IndApplyRefine
public import ConAgua.Front.IndInstallRefine2
import ConAgua.L.WordOff
import ConAgua.Arena.DeclRec
import ConAgua.Arena.AddWord
public import ConAgua.Front.FrontPreOK1

@[expose] public section

/-!
# `install_ind_d` refines `installIndD`, V: the block

`installW_twin`: `install_ind_d` (after `validate_ind_d`) against the twin's `installIndD`: the
block's slots and constant records in `DLP`, above the old top, pushed as one `DECL` record of kind
`6`; the result is the twin's state with the `indDecl` pushed (`StateDR`, `IndDeclAt` with `t` the
final top), the arena untouched (`ArenaD`).
-/

open L.Arena
open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec CVRec RuleRec)


namespace L.Front.Ind

instance : Inhabited IndTypeRec := ⟨⟨⟨0, [], 0⟩, [], false, false, 0, 0, 0, [], none, none, none, none, none⟩⟩
instance : Inhabited IndRecRec := ⟨⟨⟨0, [], 0⟩, false, false, 0, 0, 0, 0, [], []⟩⟩

theorem CVF.congr {b : ByteArray} {m m' : Mem} {p : Nat} {cv : CVRec} (h : m'.arr64 IFR = m.arr64 IFR)
    (hF : CVF b m p cv) : CVF b m' p cv := by
  unfold CVF wd at *; rw [h]; exact hF

theorem CtF.congr {b : ByteArray} {m m' : Mem} {p : Nat} {ct : IndCtorRec} (h : m'.arr64 IFR = m.arr64 IFR)
    (hF : CtF b m p ct) : CtF b m' p ct := by
  unfold CtF CVF OptW NumW wd at *; rw [h]; exact hF

theorem RecF.congr {b : ByteArray} {m m' : Mem} {p : Nat} {rc : IndRecRec} (h : m'.arr64 IFR = m.arr64 IFR)
    (h' : m'.arr64 IFL = m.arr64 IFL) (hF : RecF b m p rc) : RecF b m' p rc := by
  unfold RecF RuleF CVF BoolW NumW NumsF topN wd at *; rw [h, h']; exact hF

theorem getElem!_eq {α : Type} [Inhabited α] (l : List α) (k : Nat) (h : k < l.length) : l[k]! = l[k] :=
  getElem!_pos l k h

/-- A memory from which a frame keeps the words outside `[lo, hi)` below the top keeps a slot outside
it and a record above `hi`. -/
theorem slot_keep {m m' : Mem} {lo hi : Nat}
    (ht : topN m DLP ≤ topN m' DLP)
    (hk : ∀ i, 1 ≤ i → i ≤ topN m DLP → (i < lo ∨ hi ≤ i) → wd m' DLP i = wd m DLP i)
    {s : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ topN m DLP) (hs : s < lo ∨ hi ≤ s)
    {ci : IConstantInfo} (hhi : 1 ≤ hi) (hp : hi ≤ (wd m DLP s).toNat) (hr : RecAt m (wd m DLP s).toNat ci) :
    wd m' DLP s = wd m DLP s ∧ RecAt m' (wd m' DLP s).toNat ci := by
  have e := hk s hs1 hs2 hs
  refine ⟨e, ?_⟩
  rw [e]
  exact hr.keep ht (fun i h1 h2 => hk i (by omega) h2 (.inr (by omega)))

theorem block_get {α : Type} [Inhabited α] (A B C : List α) (j : Nat) :
    (A ++ B ++ C)[j]! = if j < A.length then A[j]! else if j < A.length + B.length then B[j - A.length]!
      else C[j - A.length - B.length]! := by
  rw [List.append_assoc]
  by_cases h1 : j < A.length
  · rw [ite_eq_left h1, getElem!_pos (A ++ (B ++ C)) j (by simp; omega), getElem!_pos A j h1,
      List.getElem_append_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : j < A.length + B.length
    · rw [ite_eq_left h2, getElem!_pos (A ++ (B ++ C)) j (by simp; omega), getElem!_pos B (j - A.length) (by omega),
        List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    · rw [ite_eq_right h2]
      by_cases h3 : j < A.length + B.length + C.length
      · rw [getElem!_pos (A ++ (B ++ C)) j (by simp; omega), getElem!_pos C (j - A.length - B.length) (by omega),
          List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      · rw [getElem!_neg (A ++ (B ++ C)) j (by simp; omega), getElem!_neg C (j - A.length - B.length) (by omega)]

theorem getElem?_of_wd {m m' : Mem} {j : Nat} (hs : (m'.arr64 DLP).size = (m.arr64 DLP).size)
    (hj : j < (m.arr64 DLP).size) (h : wd m' DLP j = wd m DLP j) : (m'.arr64 DLP)[j]? = (m.arr64 DLP)[j]? := by
  rw [wd_some _ _ _ (by omega), wd_some _ _ _ hj, h]

/-- `mapM` over equal computations (on the list's members). -/
theorem mapM_congr_mem {α β : Type} {f g : α → AM β} :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x (by simp), mapM_congr_mem xs (fun y hy => h y (by simp [hy]))]

/-- What an ok `install_ind_d` from `m` gives at `m'`: the twin's `installIndD` accepts at a
related state, the arena kept, only `DLP` and `DECL` written, one record appended (`DGrow`). -/
def InstallPost (st : StateD) (a : AState) (tys : List IndTypeRec) (ordered : List (IndCtorRec × NIdx))
    (rcs : List IndRecRec) (np : Word) (m m' : Mem) : Prop :=
  (∃ st', (ConRon.Arena.Frontend.installIndD st tys ordered rcs np.toNat).run a = .ok (st', a) ∧
    StateDR m' st') ∧ ArenaD m' a ∧ MemFrame [DLP, DECL] [] m m' ∧ DGrow m m'

/-- **`install_ind_d`, both outcomes** (after `validate_ind_d`), against the twin's `installIndD`:
an ok run pushes the block (`InstallPost`); a reject is a read of the block's records failing in
the twin (`type_ref`, `ctorR_ref`, `recR_ref` through the loops, `instGo_ref`). -/
@[refines ConRon.Arena.Frontend.installIndD]
theorem install_ref {p : Prog} (hAL : IndApplyLookups p) (hII : IndInstallLookups p) {b : ByteArray}
    (hb : b.size < 2 ^ 63) (n : Nat) {m : Mem} {a : AState} {st : StateD}
    (hA : ArenaD m a) (hD : StateDR m st) (hm : m.arr8 IN = b.data)
    {to tn co cn ro rn oo tf np : Word} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} {ordered : List (IndCtorRec × NIdx)}
    (hF : IndFR b m to tn co cn ro rn tys cts rcs) (hIFR : topN m IFR < 2 ^ 62)
    (hIFL : topN m IFL < 2 ^ 62) (hord : ordered.length = cts.length)
    (hoo : oo.toNat + cts.length < 2 ^ 63) (htf : tf.toNat + cts.length < 2 ^ 63)
    (hptr : ∀ p (hp : p < ordered.length), ∃ k, ∃ _ : k < cts.length,
      wd m IFL (oo.toNat + p) = co + 10 * UInt64.ofNat k ∧ HW (wd m IFL (tf.toNat + p)) ∧
        ordered[p] = (cts[k], decI (wd m IFL (tf.toNat + p))))
    (hnp : np.toNat < 2 ^ 63) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (installE p n m to tn oo tf cn ro rn np)
      (fun v => InstallPost st a tys ordered rcs np m v.2)
      (ErrClaim (ConRon.Arena.Frontend.installIndD st tys ordered rcs np.toNat) a) := by
  obtain ⟨hTn, hTy, hCn, hCt, hRn, hRc⟩ := hF
  have hL := StateDR.lkR hD
  have hps := hL.psize
  have hpt := hL.ptop
  have hTyB := hTy.2.1
  have hCtB := hCt.2.1
  have hRcB := hRc.2.1
  -- the twin, in the shape of the loops
  have hRe : ∀ r ∈ rcs, (fun r : IndRecRec => (do
      let rules ← r.rules.mapM (ConRon.Arena.Frontend.parseRuleD st)
      let cv ← parseCVD st r.cv
      let s3 ← addWord (← addWord r.numParams r.numMotives) r.numMinors
      let s4 ← addWord s3 r.numIndices
      pure (IConstantInfo.recInfo cv s4 s3 r.k rules) : AM _)) r = recT st r := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    -- the four counts are below `10 ^ 18`, so their sums are below a word
    obtain ⟨-, -, fI, fMi, fMo, fP, -⟩ := hRc.2.2 k hk
    have b1 : rcs[k].numParams + rcs[k].numMotives < 2 ^ 64 := by
      have := fP.2; have := fMo.2; omega
    have b2 : rcs[k].numParams + rcs[k].numMotives + rcs[k].numMinors < 2 ^ 64 := by
      have := fP.2; have := fMo.2; have := fMi.2; omega
    have b3 : rcs[k].numParams + rcs[k].numMotives + rcs[k].numMinors + rcs[k].numIndices < 2 ^ 64 := by
      have := fP.2; have := fMo.2; have := fMi.2; have := fI.2; omega
    simp only [L.Arena.addWord_of_lt b1, L.Arena.addWord_of_lt b2, L.Arena.addWord_of_lt b3, pure_bind]
    rfl
  have eC : (fun (x : IndCtorRec × NIdx) => match x with
      | (c, T) => (do pure (IConstantInfo.ctorInfo (← parseCVD st c.cv) c.numParams c.numFields T) : AM _)) =
      fun c => ctT st c.1 c.2 := funext fun ⟨_, _⟩ => rfl
  have hTw : ConRon.Arena.Frontend.installIndD st tys ordered rcs np.toNat =
      (tys.mapM (tyT st) >>= fun types => (ordered.mapM fun c => ctT st c.1 c.2) >>= fun ctors =>
        rcs.mapM (recT st) >>= fun recs =>
          ConRon.Arena.Frontend.pushDecl st (.indDecl (types ++ ctors ++ recs) np.toNat)) := by
    unfold ConRon.Arena.Frontend.installIndD
    rw [eC, mapM_congr_mem rcs hRe]; rfl
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [installE]
  by_cases hbig : 4294967296 ≤ tn ∨ 4294967296 ≤ cn ∨ 4294967296 ≤ rn
  · rw [ite_eq_left hbig]; exact fun _ hk => absurd (by decide) hk
  rw [ite_eq_right hbig]
  have ht32 : tn.toNat < 2 ^ 32 := Classical.byContradiction fun h' =>
    hbig (.inl (UInt64.le_iff_toNat_le.mpr (by simp; omega)))
  have hc32 : cn.toNat < 2 ^ 32 := Classical.byContradiction fun h' =>
    hbig (.inr (.inl (UInt64.le_iff_toNat_le.mpr (by simp; omega))))
  have hr32 : rn.toNat < 2 ^ 32 := Classical.byContradiction fun h' =>
    hbig (.inr (.inr (UInt64.le_iff_toNat_le.mpr (by simp; omega))))
  have hN : (tn + cn + rn).toNat = tys.length + cts.length + rcs.length := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; omega
  rcases h1 : allocW m DLP (tn + cn + rn) with _ | ⟨bo, m₁⟩
  · rw [liftE_none, installE.k_dind_alloc.none]; exact fun _ hk => absurd Err.cls_oob hk
  rw [liftE_some, installE.k_dind_alloc.arm1]
  obtain ⟨P1, P2, P3, P4, P5⟩ := allocP_facts hps hpt h1
  rw [hN] at P3 P4
  have hL1 : LkR m₁ st := hL.frame P1.frame (by rw [P3, P1.size DLP]; omega)
  have hifr1 : m₁.arr64 IFR = m.arr64 IFR := P1.other IFR (by decide) (by decide)
  have hifl1 : m₁.arr64 IFL = m.arr64 IFL := P1.other IFL (by decide) (by decide)
  have hm1 : m₁.arr8 IN = b.data := P1.bytes.trans hm
  -- the types
  rw [instTypesE_eq]
  have hT := instGo_ref (G := closedNV p _root_.L.Checker.nvFns = true) a tys (tyT st)
    (fun n m _ q => typeE p n m q)
    (fun _ j => to + 13 * j) m₁ bo tn hTn (fun n' mi k hLi hf hby hk => by
      have hifr : mi.arr64 IFR = m.arr64 IFR := by rw [hf.arr IFR (by decide) (by decide), hifr1]
      have hk' := @L.toNat_ofNat_of_lt k (by omega)
      have hw : (to + 13 * UInt64.ofNat k).toNat = to.toNat + 13 * k := by
        have := w_addmul to (UInt64.ofNat k) 13 (by decide) (by rw [hk']; omega)
        rw [hk'] at this; exact this
      rw [getElem!_eq _ _ hk]
      exact type_ref hAL hII hb n' a hLi (hby.trans hm1) (by rw [hw]; exact ((hTy.2.2 k hk).1).congr hifr)
        (by rw [hw]; have h := (hTy.2.2 k hk).2.2.2.2.2.2.2.2; simp only [wd] at h ⊢; rw [hifr]; exact h)
        (by rw [hw]; omega))
    n m₁ 0 hL1 (MemFrame.refl _ _ _) rfl (by simp) (by omega) (by omega)
  rcases h2 : instGo (fun n m _ q => typeE p n m q) (fun _ j => to + 13 * j) n m₁ bo tn 0 with
    e | ⟨u2, m₂⟩
  · rw [h2] at hT; rw [installE.k_inst_types.none]
    intro hG hk; rw [hTw]; exact ErrClaim.bind_left (by simpa using hT hG) hk
  rw [h2] at hT
  rw [installE.k_inst_types.arm1]
  obtain ⟨T1, T2, T3, T0, T4, T5⟩ := hT
  dsimp only at T1 T2 T3 T0 T4 T5
  simp only [UInt64.toNat_zero, Nat.add_zero] at T4 T5
  have rT : (tys.mapM (tyT st)).run a = .ok (tys.map fun t => resOf (tyT st t) a, a) :=
    mapM_run _ _ a tys (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have := (T5 k hk (Nat.zero_le _)).1; rwa [getElem!_eq _ _ hk] at this)
  -- the constructors
  have hbt : (bo + tn).toNat = bo.toNat + tys.length := by rw [L.toNat_add_of_lt _ _ (by omega), hTn]
  rw [instCtorsE_eq]
  have hC := instGo_ref (G := closedNV p _root_.L.Checker.nvFns = true) a ordered (fun c => ctT st c.1 c.2)
    (fun n m j q => ctorRE p n m q (rdW (m.arr64 IFL) (tf + j)))
    (fun m j => rdW (m.arr64 IFL) (oo + j)) m₂ (bo + tn) cn (by rw [hCn, hord])
    (fun n' mi p' hLi hf hby hp => by
      have hifr : mi.arr64 IFR = m.arr64 IFR := by
        rw [hf.1 IFR (by decide) (by decide), T1.1 IFR (by decide) (by decide), hifr1]
      have hifl : mi.arr64 IFL = m.arr64 IFL := by
        rw [hf.1 IFL (by decide) (by decide), T1.1 IFL (by decide) (by decide), hifl1]
      obtain ⟨k, hk, hw, htt, hok⟩ := hptr p' hp
      have hp' := @L.toNat_ofNat_of_lt p' (by omega)
      have hrd : rdW (mi.arr64 IFL) (oo + UInt64.ofNat p') = co + 10 * UInt64.ofNat k := by
        rw [hifl, rdW_wdI _ _ _ _ (by rw [hp']; omega), hp', hw]
      have hrdT : rdW (mi.arr64 IFL) (tf + UInt64.ofNat p') = wd m IFL (tf.toNat + p') := by
        rw [hifl, rdW_wdI _ _ _ _ (by rw [hp']; omega), hp']
      have hk' := @L.toNat_ofNat_of_lt k (by omega)
      have hw' : (co + 10 * UInt64.ofNat k).toNat = co.toNat + 10 * k := by
        have := w_addmul co (UInt64.ofNat k) 10 (by decide) (by rw [hk']; omega)
        rw [hk'] at this; exact this
      rw [getElem!_eq _ _ hp, hok]
      dsimp only
      rw [hrd, hrdT]
      exact ctorR_ref hAL hII hb n' a hLi (hby.trans (T0.trans hm1))
        (by rw [hw']; exact (hCt.2.2 k hk).congr hifr) (by rw [hw']; omega) htt)
    n m₂ 0 T3 (MemFrame.refl _ _ _) rfl (by simp) (by rw [hbt]; omega) (by rw [hbt, hord]; omega)
  rcases h3 : instGo (fun n m j q => ctorRE p n m q (rdW (m.arr64 IFL) (tf + j)))
      (fun m j => rdW (m.arr64 IFL) (oo + j)) n m₂ (bo + tn) cn 0 with e | ⟨u3, m₃⟩
  · rw [h3] at hC; rw [installE.k_inst_ctors.none]
    intro hG hk; rw [hTw]
    exact ErrClaim.bind_right rT (ErrClaim.bind_left (by simpa using hC hG)) hk
  rw [h3] at hC
  rw [installE.k_inst_ctors.arm1]
  obtain ⟨C1, C2, C3, C0, C4, C5⟩ := hC
  dsimp only at C1 C2 C3 C0 C4 C5
  rw [hbt, hord] at C4 C5
  simp only [UInt64.toNat_zero, Nat.add_zero] at C4 C5
  have rC : (ordered.mapM fun c => ctT st c.1 c.2).run a =
      .ok (ordered.map fun c => resOf (ctT st c.1 c.2) a, a) :=
    mapM_run _ _ a ordered (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have := (C5 k (hord ▸ hk) (Nat.zero_le _)).1; rwa [getElem!_eq _ _ hk] at this)
  -- the recursors
  have hbtc : (bo + tn + cn).toNat = bo.toNat + tys.length + cts.length := by
    rw [L.toNat_add_of_lt _ _ (by rw [hbt]; omega), hbt, hCn]
  rw [instRecsE_eq]
  have hR := instGo_ref (G := closedNV p _root_.L.Checker.nvFns = true) a rcs (recT st)
    (fun n m _ q => recRE p n m q)
    (fun _ j => ro + 13 * j) m₃ (bo + tn + cn) rn hRn
    (fun n' mi k hLi hf hby hk => by
      have hifr : mi.arr64 IFR = m.arr64 IFR := by
        rw [hf.1 IFR (by decide) (by decide), C1.1 IFR (by decide) (by decide),
          T1.1 IFR (by decide) (by decide), hifr1]
      have hifl : mi.arr64 IFL = m.arr64 IFL := by
        rw [hf.1 IFL (by decide) (by decide), C1.1 IFL (by decide) (by decide),
          T1.1 IFL (by decide) (by decide), hifl1]
      have hk' := @L.toNat_ofNat_of_lt k (by omega)
      have hw : (ro + 13 * UInt64.ofNat k).toNat = ro.toNat + 13 * k := by
        have := w_addmul ro (UInt64.ofNat k) 13 (by decide) (by rw [hk']; omega)
        rw [hk'] at this; exact this
      rw [getElem!_eq _ _ hk]
      exact recR_ref hAL hII hb n' a hLi (hby.trans (C0.trans (T0.trans hm1)))
        (by rw [hw]; exact (hRc.2.2 k hk).congr hifr hifl) (by rw [hw]; omega)
        (by unfold topN wd; rw [hifl]; exact hIFL))
    n m₃ 0 C3 (MemFrame.refl _ _ _) rfl (by simp) (by rw [hbtc]; omega) (by rw [hbtc]; omega)
  rcases h4 : instGo (fun n m _ q => recRE p n m q) (fun _ j => ro + 13 * j) n m₃ (bo + tn + cn) rn 0
    with e | ⟨u4, m₄⟩
  · rw [h4] at hR; rw [installE.k_inst_recs.none]
    intro hG hk; rw [hTw]
    exact ErrClaim.bind_right rT (ErrClaim.bind_right rC (ErrClaim.bind_left (by simpa using hR hG))) hk
  rw [h4] at hR
  rw [installE.k_inst_recs.arm1]
  obtain ⟨R1, R2, R3, R0, R4, R5⟩ := hR
  dsimp only at R1 R2 R3 R0 R4 R5
  rw [hbtc] at R4 R5
  simp only [UInt64.toNat_zero, Nat.add_zero] at R4 R5
  have rR : (rcs.mapM (recT st)).run a = .ok (rcs.map fun r => resOf (recT st r) a, a) :=
    mapM_run _ _ a rcs (fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have := (R5 k hk (Nat.zero_le _)).1; rwa [getElem!_eq _ _ hk] at this)
  rcases h : pushW m₄ 6 0 bo (tn + cn + rn) np 0 0 0 with _ | m'
  · rw [liftE_none, installE.k_decl_push.eq_def]; exact fun _ hk => absurd Err.cls_oob hk
  rw [liftE_some, installE.k_decl_push.eq_def, RefC_ok]
  dsimp only
  unfold InstallPost
  -- the push
  have hfr4 : MemFrame [DLP] [] m m₄ := P1.frame.trans (T1.trans (C1.trans R1))
  have hdecl4 : m₄.arr64 DECL = m.arr64 DECL := hfr4.arr DECL (by decide) (by decide)
  obtain ⟨G1, G2, G3, G4, G5, w0, w1, w2, w3, w4, w5, w6, w7⟩ :=
    pushW_facts m₄ m' _ _ _ _ _ _ _ _ (rdW (m.arr64 DECL) 0) (by rw [hdecl4]) h
      (by rw [hdecl4]; exact hD.decls.dsize)
  refine ⟨⟨{ st with decls := st.decls.push (.indDecl ((tys.map fun t => resOf (tyT st t) a) ++
    (ordered.map fun c => resOf (ctT st c.1 c.2) a) ++ (rcs.map fun r => resOf (recT st r) a)) np.toNat) },
    ?_, ?_⟩, ?_, (hfr4.mono (by simp) (by simp)).trans (G1.mono (by simp) (by simp)), ?_⟩
  · rw [hTw, run_bind _ _ a _ rT, run_bind _ _ a _ rC, run_bind _ _ a _ rR]; rfl
  rotate_left
  · have hf : MemFrame [DLP, DECL] [] m m' :=
      (hfr4.mono (by simp) (by simp)).trans (G1.mono (by simp) (by simp))
    exact ⟨ArenaR.frame_ext _ _ (by simp [DLP, DECL]) (by simp) _ _ hf _ hA.base,
      DerR.frameT hf (by simp [DLP, DECL]) hA.der⟩
  rotate_left
  · -- `StateDR`: the record pushed
    have hf : MemFrame [DLP, DECL] [] m m' :=
      (hfr4.mono (by simp) (by simp)).trans (G1.mono (by simp) (by simp))
    have hfr : ∀ B, B ≠ DLP → B ≠ DECL → B ≠ CTL → m'.arr64 B = m.arr64 B :=
      fun B h1 h2 h3 => hf.arr B (by simp [h1, h2]) (TieredArray.t0_ne h3)
    have hcn' : (rdW (m.arr64 DECL) 0).toNat = st.decls.size := hD.decls.count
    have hm'P : m'.arr64 DLP = m₄.arr64 DLP := G1.1 DLP (by simp) (by decide)
    have hc1 : (rdW (m.arr64 DECL) 0 + 1).toNat = (rdW (m.arr64 DECL) 0).toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hD0 : (m'.arr64 DECL)[0]?.getD 0 = rdW (m.arr64 DECL) 0 + 1 := by rw [G4]; rfl
    have hs4 : (m₄.arr64 DLP).size = (m.arr64 DLP).size := hfr4.size DLP
    have hpt4 := R3.ptop
    have hP0 : ((m'.arr64 DLP)[0]?.getD 0).toNat = topN m₄ DLP := by rw [hm'P]; rfl
    have hP00 : ((m.arr64 DLP)[0]?.getD 0).toNat = topN m DLP := rfl
    have hkeep : ∀ j, 1 ≤ j → j ≤ topN m DLP → wd m₄ DLP j = wd m DLP j := fun j h1 h2 => by
      rw [R4 j h1 (by omega) (.inl (by omega)), C4 j h1 (by omega) (.inl (by omega)),
        T4 j h1 (by omega) (.inl (by omega)), P1.keep j h1 h2]
    refine ⟨hD.names.frame hf (.inl rfl) (by simp [DLP, DECL, idArrs, NID, LID, EID, NIDS, LIDS, EIDS]) (by simp),
      hD.levels.frame hf (.inr (.inl rfl)) (by simp [DLP, DECL, idArrs, NID, LID, EID, NIDS, LIDS, EIDS]) (by simp),
      hD.exprs.frame hf (.inr (.inr rfl)) (by simp [DLP, DECL, idArrs, NID, LID, EID, NIDS, LIDS, EIDS]) (by simp), ?_,
      by rw [hf.size, hf.size]; exact hD.ifs⟩
    rw [hcn'] at G3 G5
    refine DeclsF.push _ _ _ _ _ _ hD.decls (by rw [G1.size, hdecl4]) (by rw [hm'P, hs4])
      (by rw [hD0, hc1, hcn']) (by rw [← hdecl4]; omega)
      (by rw [hP0, hP00]; omega) (by rw [hP0]; rw [hs4] at hpt4; omega)
      (fun j hj0 hj => by rw [G5 j hj0 hj, hdecl4])
      (fun j hj0 hj => by rw [hm'P]; exact getElem?_of_wd hs4 (by omega) (hkeep j hj0 (by omega))) ?_
      (fun _ _ e => by cases e; exact hnp)
    -- the new record
    unfold DeclAtF
    rw [← hcn']
    refine ⟨w0, by rw [w4], topN m₄ DLP, by rw [hP0]; exact Nat.le_refl _, ?_⟩
    rw [w2, w3, hN, hm'P]
    unfold decCIs
    have hAg : ∀ p, 1 ≤ p → AgreesFrom (trunc (m₄.arr64 DLP) (topN m₄ DLP)) m₄ p := fun p hp i h1 h2 => by
      rw [trunc_get _ _ _ (by omega) h2 (by omega), wd_some _ _ _ (by omega)]
    have hslot : ∀ s ci, 1 ≤ s → s ≤ topN m₄ DLP → 1 ≤ (wd m₄ DLP s).toNat →
        RecAt m₄ (wd m₄ DLP s).toNat ci →
        (do L.Arena.decCI (aread (trunc (m₄.arr64 DLP) (topN m₄ DLP)))
                (← L.Arena.nat? (aread (trunc (m₄.arr64 DLP) (topN m₄ DLP))) s)) = some ci := by
      intro s ci h1 h2 h3 hr
      have e : (trunc (m₄.arr64 DLP) (topN m₄ DLP))[s]? = some (wd m₄ DLP s) := hAg 1 (Nat.le_refl _) s h1 h2
      simp [L.Arena.nat?, aread_apply, e, hr _ (hAg _ h3)]
    have hTlen : (tys.map fun t => resOf (tyT st t) a).length = tys.length := by simp
    have hClen : (ordered.map fun c => resOf (ctT st c.1 c.2) a).length = cts.length := by simp [hord]
    have hRlen : (rcs.map fun r => resOf (recT st r) a).length = rcs.length := by simp
    rw [L.Arena.mapM_some_of _ (fun j => ((tys.map fun t => resOf (tyT st t) a) ++
        (ordered.map fun c => resOf (ctT st c.1 c.2) a) ++ (rcs.map fun r => resOf (recT st r) a))[j]!) _
      (fun j hj => ?_)]
    · congr 1
      have := range_map_getElem! ((tys.map fun t => resOf (tyT st t) a) ++
        (ordered.map fun c => resOf (ctT st c.1 c.2) a) ++ (rcs.map fun r => resOf (recT st r) a)) id
      simp only [List.map_id, List.length_append, hTlen, hClen, hRlen, id] at this
      exact this
    have hj' := List.mem_range.mp hj
    rw [block_get, hTlen, hClen]
    by_cases h1 : j < tys.length
    · rw [ite_eq_left h1, getElem!_pos _ _ (by simp; omega), List.getElem_map]
      obtain ⟨-, x2, x3⟩ := T5 j h1 (Nat.zero_le _)
      rw [getElem!_eq _ _ h1] at x3
      obtain ⟨y1, y2⟩ := slot_keep C2 C4 (s := bo.toNat + j) (by omega) (by omega) (.inl (by omega))
        (by omega) (by omega) x3
      obtain ⟨z1, z2⟩ := slot_keep R2 R4 (s := bo.toNat + j) (by omega) (by omega) (.inl (by omega))
        (by omega) (by rw [y1]; omega) y2
      exact hslot _ _ (by omega) (by omega) (by rw [z1, y1]; omega) z2
    rw [ite_eq_right h1]
    by_cases h2 : j < tys.length + cts.length
    · rw [ite_eq_left h2, getElem!_pos _ _ (by simp; omega), List.getElem_map]
      obtain ⟨-, x2, x3⟩ := C5 (j - tys.length) (by omega) (Nat.zero_le _)
      rw [getElem!_eq _ _ (by omega), show bo.toNat + tys.length + (j - tys.length) = bo.toNat + j by omega]
        at x3
      rw [show bo.toNat + tys.length + (j - tys.length) = bo.toNat + j by omega] at x2
      obtain ⟨z1, z2⟩ := slot_keep R2 R4 (s := bo.toNat + j) (by omega) (by omega) (.inl (by omega))
        (by omega) (by omega) x3
      exact hslot _ _ (by omega) (by omega) (by rw [z1]; omega) z2
    · rw [ite_eq_right h2, getElem!_pos _ _ (by simp; omega), List.getElem_map]
      obtain ⟨-, x2, x3⟩ := R5 (j - tys.length - cts.length) (by omega) (Nat.zero_le _)
      rw [getElem!_eq _ _ (by omega),
        show bo.toNat + tys.length + cts.length + (j - tys.length - cts.length) = bo.toNat + j by omega] at x3
      rw [show bo.toNat + tys.length + cts.length + (j - tys.length - cts.length) = bo.toNat + j by omega] at x2
      exact hslot _ _ (by omega) (by omega) (by omega) x3

  · -- one record appended
    have hm'P : m'.arr64 DLP = m₄.arr64 DLP := G1.1 DLP (by simp) (by decide)
    have hs4 : (m₄.arr64 DLP).size = (m.arr64 DLP).size := hfr4.size DLP
    have hkeep : ∀ j, 1 ≤ j → j ≤ topN m DLP → wd m₄ DLP j = wd m DLP j := fun j h1 h2 => by
      rw [R4 j h1 (by omega) (.inl (by omega)), C4 j h1 (by omega) (.inl (by omega)),
        T4 j h1 (by omega) (.inl (by omega)), P1.keep j h1 h2]
    have hc1 : (rdW (m.arr64 DECL) 0 + 1).toNat = (rdW (m.arr64 DECL) 0).toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hcnt : dcnt m = (rdW (m.arr64 DECL) 0).toNat := rfl
    have hcnt' : dcnt m' = dcnt m + 1 := by
      rw [show dcnt m' = (rdW (m.arr64 DECL) 0 + 1).toNat by unfold dcnt; rw [G4]; rfl, hc1, hcnt]
    refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun x h1 h2 => ?_, ?_⟩
    rotate_right
    · show topN m DLP ≤ topN m' DLP
      have e : topN m' DLP = topN m₄ DLP := by simp only [topN, wd, hm'P]
      rw [e]; omega
    · rw [G5 j h1 (by omega), hdecl4]
    · have h2' : j ≤ topN m DLP := h2
      rw [hm'P]; exact getElem?_of_wd hs4 (by omega) (hkeep j h1 h2')
    · have hx : x = (rdW (m.arr64 DECL) 0).toNat := by omega
      subst hx
      refine ⟨fun h6 => absurd w0 h6, fun _ => ?_⟩
      rw [w2]
      intro h0
      have := congrArg UInt64.toNat h0
      simp only [UInt64.toNat_zero] at this
      omega

end L.Front.Ind
