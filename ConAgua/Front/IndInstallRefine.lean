module

import ConAgua.Front.IndApplyRefine2
public import ConAgua.Front.IndApplySpec2
public import Std.Tactic.BVDecide.Normalize.Prop
import ConAgua.Front.ApplyDeclRefine
import ConAgua.Front.ApplyExprRefine
import ConAgua.Front.IndApplyRefine
public import ConAgua.Front.IndRel
public import ConAgua.Front.StateDR
import ConAgua.L.WordOff
import ConAgua.Arena.DeclRec
public import ConAgua.Arena.RecLayout.CIDec

@[expose] public section

/-!
# `install_ind_d` refines `installIndD`, I: the constant records in `DLP`

Every record the install writes is allocated above `DLP`'s top and decodes (`decCI`) as the twin's
constant once it is written; later allocations keep it (`PExt`). The pieces: `cvW_facts` (a
constant value: name, the universe parameters' `lp_put` slice, type), `capsM`, `ruleM`, the three
record kinds (`typeW_dec`, `ctorRW_dec`, `recRW_dec`).
-/

open L.Arena
open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec CVRec RuleRec)
open ConAgua.Front.FieldsLink
open L.Front.Fields (listN itemsN)


namespace L.Front.Ind

/-! ## The pool's growth -/

/-- **What the install does to `DLP`**: appends (its top grows, the words up to the old top kept),
nothing else. -/
structure PExt (m m' : Mem) : Prop where
  frame : MemFrame [DLP] [] m m'
  top : topN m DLP ≤ topN m' DLP
  keep : ∀ i, 1 ≤ i → i ≤ topN m DLP → wd m' DLP i = wd m DLP i
  /-- The input bytes are kept (`ind_cv` reads the universe parameters from them). -/
  bytes : m'.arr8 IN = m.arr8 IN

theorem PExt.refl (m : Mem) : PExt m m := ⟨MemFrame.refl _ _ _, Nat.le_refl _, fun _ _ _ => rfl, rfl⟩

theorem PExt.trans {m₁ m₂ m₃ : Mem} (h₁ : PExt m₁ m₂) (h₂ : PExt m₂ m₃) : PExt m₁ m₃ :=
  ⟨h₁.frame.trans h₂.frame, Nat.le_trans h₁.top h₂.top,
    fun i h1 h2 => (h₂.keep i h1 (Nat.le_trans h2 h₁.top)).trans (h₁.keep i h1 h2),
    h₂.bytes.trans h₁.bytes⟩

theorem PExt.other {m m' : Mem} (h : PExt m m') (A : ArrId) (h1 : A ≠ DLP) (h2 : A ≠ CTL) :
    m'.arr64 A = m.arr64 A := h.frame.1 A (by simp [h1]) (TieredArray.t0_ne h2)

theorem PExt.size {m m' : Mem} (h : PExt m m') (A : ArrId) : (m'.arr64 A).size = (m.arr64 A).size :=
  h.frame.size A

/-- A write at an index above the top keeps a `PExt`. -/
theorem PExt.set {m m' : Mem} (h : PExt m m') (i v : Word) (hi : topN m DLP < i.toNat)
    (ht : 0 < i.toNat) : PExt m (m'.set64 DLP i v) :=
  ⟨h.frame.trans (MemFrame.set64 _ _ (by decide) _ _), by
    have := h.top; simp only [topN, wd_setA]
    rw [ite_eq_right (by omega)]; exact this, fun j h1 h2 => by
      rw [wd_setA, ite_eq_right (by omega)]; exact h.keep j h1 h2, h.bytes⟩

/-- The `DLP` allocator. -/
theorem allocP_facts {m m' : Mem} {k o : Word} (hs : (m.arr64 DLP).size < 2 ^ 63)
    (ht : topN m DLP + 1 ≤ (m.arr64 DLP).size) (h : allocW m DLP k = some (o, m')) :
    PExt m m' ∧ o.toNat = topN m DLP + 1 ∧ topN m' DLP = topN m DLP + k.toNat ∧
      topN m DLP + 1 + k.toNat ≤ (m.arr64 DLP).size ∧ (∀ i, i ≠ 0 → wd m' DLP i = wd m DLP i) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := allocW_factsA (by decide) hs (by omega) h
  have hb : m'.arr8 IN = m.arr8 IN := by
    unfold allocW at h; split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h; rfl
  exact ⟨⟨a5, by omega, fun i h1 _ => a4 i (by omega), hb⟩, a1, a2, a3, a4⟩

/-! ## The truncated pool -/

theorem trunc_get (P : Array Word) (t j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ t) (hs : t < P.size) :
    (trunc P t)[j]? = P[j]? := by
  simp only [trunc, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, Array.getElem?_extract,
    Array.size_extract, Nat.sub_zero, Nat.zero_add]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]


theorem lkR_name {m : Mem} {st : StateD} (hD : LkR m st) {x w : Word} (a : AState)
    (h : lkW m NID x = some w) :
    (st.name x.toNat).run a = .ok (decI w, a) ∧ HW w := by
  unfold lkW at h
  split at h
  · rename_i hok
    cases h
    obtain ⟨h1, h2⟩ := hD.names.read _ _ _ _ hok
    exact ⟨by simp [StateD.name, h1]; rfl, h2⟩
  · cases h

theorem lkR_expr {m : Mem} {st : StateD} (hD : LkR m st) {x w : Word} (a : AState)
    (h : lkW m EID x = some w) :
    (getDeclD st x.toNat).run a = .ok (decE w, a) ∧ HW w := by
  unfold lkW at h
  split at h
  · rename_i hok
    cases h
    obtain ⟨h1, h2⟩ := hD.exprs.read _ _ _ _ hok
    exact ⟨by simp [getDeclD, StateD.expr, h1, decE_eq]; rfl, h2⟩
  · cases h

/-- The pool `P` holds `m`'s `DLP` words from `lo` up to `m`'s top. -/
def AgreesFrom (P : Array Word) (m : Mem) (lo : Nat) : Prop :=
  ∀ i, lo ≤ i → i ≤ topN m DLP → P[i]? = some (wd m DLP i)

theorem itemsR_length : ∀ (xs : List Word) (us : List Nat), ItemsR xs us → xs.length = us.length
  | [], [], _ => rfl
  | _ :: xs, _ :: us, h => by simp [itemsR_length xs us h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem wd_some (m : Mem) (A : ArrId) (i : Nat) (h : i < (m.arr64 A).size) :
    (m.arr64 A)[i]? = some (wd m A i) := by
  simp [wd, Array.getElem?_eq_getElem h]

theorem range_map_getElem! {α β : Type} [Inhabited α] (l : List α) (g : α → β) :
    (List.range l.length).map (fun j => g l[j]!) = l.map g := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range]; rw [getElem!_pos l j h1]

theorem hd?_of {k : IdxKind} {a : Array Word} {i : Nat} {w : Word} (h : a[i]? = some w)
    (hw : HW w) : (hd? (aread a) i : Option (Idx k)) = some (decI w) := by
  simp [hd?, aread_apply, h, hw]

theorem hd?_ofR {k : IdxKind} {a : Nat → Option Word} {i : Nat} {w : Word} (h : a i = some w)
    (hw : HW w) : (hd? a i : Option (Idx k)) = some (decI w) := by
  simp [hd?, h, hw]

/-- A constant value from its words, over a reader. -/
theorem decCV_ofR {a : Nat → Option Word} {q : Nat} {wn wt s ll : Word} {f : Nat → Word}
    (h0 : a q = some wn) (hn : HW wn) (h1 : a (q + CV.lpsOff.toNat) = some s)
    (h2 : a (q + CV.lpsLen.toNat) = some ll) (h3 : a (q + CV.type.toNat) = some wt)
    (ht : HW wt)
    (hs : ∀ j < ll.toNat, a (s.toNat + j) = some (f j) ∧ HW (f j)) :
    decCV a q = some ⟨decI wn, (List.range ll.toNat).map (fun j => decI (f j)), decI wt⟩ := by
  have h2' : a (q + CV.lpsOff.toNat + 1) = some ll := by
    rw [Nat.add_assoc, ← CV.lpsLen_toNat]; exact h2
  have hsl : (hslice? a s.toNat ll.toNat : Option (List NIdx)) =
      some ((List.range ll.toNat).map fun j => decI (f j)) :=
    L.Arena.mapM_some_of _ _ _ (fun j hj => hd?_ofR (hs j (List.mem_range.mp hj)).1 (hs j (List.mem_range.mp hj)).2)
  simp [decCV, hlist?, nat?, hd?_ofR h0 hn, hd?_ofR h3 ht, h1, h2', hsl]

/-- A constant value from its words (handles below `2^32`). -/
theorem decCV_of {a : Array Word} {q : Nat} {wn wt s ll : Word} {f : Nat → Word}
    (h0 : a[q]? = some wn) (hn : HW wn) (h1 : a[q + CV.lpsOff.toNat]? = some s)
    (h2 : a[q + CV.lpsLen.toNat]? = some ll) (h3 : a[q + CV.type.toNat]? = some wt)
    (ht : HW wt)
    (hs : ∀ j < ll.toNat, a[s.toNat + j]? = some (f j) ∧ HW (f j)) :
    decCV (aread a) q = some ⟨decI wn, (List.range ll.toNat).map (fun j => decI (f j)), decI wt⟩ := by
  exact decCV_ofR h0 hn h1 h2 h3 ht hs

theorem wd_set_ne (m : Mem) (A : ArrId) (i v : Word) (j : Nat) (h : i.toNat ≠ j) :
    wd (m.set64 A i v) A j = wd m A j := by
  rw [wd_setA]; simp [h]

theorem wd_set_eq (m : Mem) (A : ArrId) (i v : Word) (j : Nat) (h : i.toNat = j)
    (hs : j < (m.arr64 A).size) : wd (m.set64 A i v) A j = v := by
  rw [wd_setA]; simp [h, hs]

/-- A record's field word `q + f` (`f` below the record's size `n`), as a number. -/
theorem fld_toNat {q f : Word} {n : Nat} (hf : f.toNat < n) (h : q.toNat + n < 2 ^ 64) :
    (q + f).toNat = q.toNat + f.toNat := L.toNat_add_of_lt _ _ (by omega)

theorem cvM_frame (m : Mem) (q n o l t : Word) : MemFrame [DLP] [] m (cvM m q n o l t) := by
  unfold cvM
  exact (((MemFrame.set64 _ _ (by decide) _ _).trans (MemFrame.set64 _ _ (by decide) _ _)).trans
    (MemFrame.set64 _ _ (by decide) _ _)).trans (MemFrame.set64 _ _ (by decide) _ _)

/-- `ind_cv`'s stores write only the value's words. -/
theorem cvM_out (m : Mem) (q n o l t : Word) (hq : q.toNat + CV.size.toNat < 2 ^ 64) (j : Nat)
    (hj : j < q.toNat ∨ q.toNat + CV.size.toNat ≤ j) : wd (cvM m q n o l t) DLP j = wd m DLP j := by
  have e : ∀ f : Word, f.toNat < CV.size.toNat → (q + f).toNat ≠ j := fun f hf => by
    rw [fld_toNat hf hq]; omega
  have := CV.size_pos
  unfold cvM
  rw [wd_set_ne _ _ _ _ _ (e _ CV.type_lt), wd_set_ne _ _ _ _ _ (e _ CV.lpsLen_lt),
    wd_set_ne _ _ _ _ _ (e _ CV.lpsOff_lt), wd_set_ne _ _ _ _ _ (by omega)]

/-- `ind_cv`'s stores hold the value's fields (`CVRecW`). -/
theorem cvM_recW (m : Mem) (q n o l t : Word) (hb : q.toNat + CV.size.toNat ≤ (m.arr64 DLP).size)
    (h64 : q.toNat + CV.size.toNat < 2 ^ 64) :
    CVRecW (aread ((cvM m q n o l t).arr64 DLP)) q.toNat n (o + 1) l t := by
  have h := cvRecW_set64 (m := m) (A := DLP) (nm := n) (lo := o + 1) (ll := l) (ty := t) hb h64
  have e : q + CV.name = q := UInt64.toNat_inj.mp (by rw [fld_toNat CV.name_lt h64, CV.name_toNat, Nat.add_zero])
  rwa [e] at h

/-- What an ok `ind_cv` from `m` gives at `m'`: the twin's `parseCVD` succeeds, the constant value's
fields at `q`, its universe parameters appended by `lp_put`; they decode as the twin's constant
value. -/
def CvPost (st : StateD) (a : AState) (cv : CVRec) (m : Mem) (q : Word) (m' : Mem) : Prop :=
  ∃ cvp, (parseCVD st cv).run a = .ok (cvp, a) ∧ MemFrame [DLP] [] m m' ∧ m'.arr8 IN = m.arr8 IN ∧
    topN m' DLP = topN m DLP + cv.levelParams.length ∧ topN m' DLP + 1 ≤ (m'.arr64 DLP).size ∧
    (∀ i, 1 ≤ i → i < q.toNat → wd m' DLP i = wd m DLP i) ∧
    (∀ i, q.toNat + CV.size.toNat ≤ i → i ≤ topN m DLP → wd m' DLP i = wd m DLP i) ∧
    (∀ P : Nat → Option Word, (∀ i, (q.toNat ≤ i ∧ i < q.toNat + CV.size.toNat) ∨
      (topN m DLP < i ∧ i ≤ topN m' DLP) → P i = some (wd m' DLP i)) → decCV P q.toNat = some cvp)

/-- **`ind_cv`, both outcomes**: an ok run is `CvPost`; a reject is the twin's `parseCVD`
failing (`decl_cv`'s reads, `declCv_ref`). -/
@[refines_part ConRon.Arena.Frontend.parseCVD "a block's constant values (ind_cv)"]
theorem cv_ref {p : Prog} (hAL : IndApplyLookups p) (hII : IndInstallLookups p) {b : ByteArray}
    (hb : b.size < 2 ^ 63) (n : Nat) {m : Mem} {st : StateD} (a : AState) (hD : LkR m st)
    (hm : m.arr8 IN = b.data) {q nm lps ty : Word} {cv : CVRec}
    (hnm : nm.toNat = cv.name) (hty : ty.toNat = cv.type) (hlps : ItemsR (listN b.data lps) cv.levelParams)
    (hq1 : 1 ≤ q.toNat) (hq : q.toNat + CV.size.toNat ≤ topN m DLP + 1) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (cvE p n m q nm lps ty)
      (fun v => CvPost st a cv m q v.2) (ErrClaim (parseCVD st cv) a) := by
  have hps := hD.psize
  have hptop : topN m DLP + 1 ≤ (m.arr64 DLP).size := hD.ptop
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [cvE]
  have hC := L.Front.declCv_ref p hAL.decl b hb st a n m hD hm ⟨0, nm, lps, ty, 0, 0, 0, 0⟩ cv
    ⟨fun _ => hnm, hlps, fun _ => hty⟩
  rcases h1 : L.Front.declCvE p n m nm lps ty with e | ⟨r, m₁⟩
  · rw [h1] at hC; rw [cvE.k_decl_cv.none]; exact hC
  rw [h1] at hC
  obtain ⟨hret, hokN, hokT, hL, hpar⟩ := hC
  dsimp only at hret hokN hokT hL hpar
  subst hret
  rw [cvE.k_decl_cv.arm1]
  simp only [List.headD_cons, List.tail_cons]
  show CvPost st a cv m q (cvM m₁ q (tblW m NID nm) (rdW (m.arr64 DLP) 0)
    (lsCntN b.data (lps + 1) 0) (tblW m EID ty))
  obtain ⟨n1, n2⟩ := lkR_name hD a (show lkW m NID nm = some (tblW m NID nm) by simp [lkW, hokN])
  obtain ⟨y1, y2⟩ := lkR_expr hD a (show lkW m EID ty = some (tblW m EID ty) by simp [lkW, hokT])
  rw [hnm] at n1; rw [hty] at y1
  clear hpar
  generalize tblW m NID nm = nh at *
  generalize tblW m EID ty = th at *
  have hrdN : (rdW (m.arr64 DLP) 0).toNat = topN m DLP := rfl
  obtain ⟨-, F1, F2, F3, F4, F5, F7, -, F6, F8⟩ := hL
  simp only [UInt64.toNat_zero, Nat.add_zero] at F1 F4 F5
  have hxs : itemsN b.data (lps + 1) = listN b.data lps := rfl
  rw [hxs] at F1 F5 F6
  have hlen := itemsR_length _ _ hlps
  have hmap := mapM_name m st hD.names _ _ hlps F6
  let cvp : IConstantVal := ⟨decI nh, (listN b.data lps).map fun x => decI (tblW m NID x), decE th⟩
  have hpc : (parseCVD st cv).run a = .ok (cvp, a) := by
    unfold parseCVD
    rw [run_bind _ _ a _ n1, run_bind _ _ a _ y1, hmap]; rfl
  have hs1 : (m₁.arr64 DLP).size = (m.arr64 DLP).size := F2.size DLP
  have htop1 : topN m₁ DLP = topN m DLP + (listN b.data lps).length := by
    show ((m₁.arr64 DLP)[0]?.getD 0).toNat = _
    rw [F7]; simp only [Option.getD_some]
    rw [L.toNat_add_of_lt _ _ (by rw [F1, hrdN]; omega), F1, hrdN]; simp
  have hq3 : q.toNat + CV.size.toNat ≤ (m₁.arr64 DLP).size := by rw [hs1]; omega
  have hq64 : q.toNat + CV.size.toNat < 2 ^ 64 := by omega
  -- the value's stores, as `cvM`: its words (`CVRecW`), the rest kept
  have hout := cvM_out m₁ q nh (rdW (m.arr64 DLP) 0) (lsCntN b.data (lps + 1) 0) th hq64
  have hsz : ((cvM m₁ q nh (rdW (m.arr64 DLP) 0) (lsCntN b.data (lps + 1) 0) th).arr64 DLP).size =
      (m.arr64 DLP).size := by rw [(cvM_frame _ _ _ _ _ _).size DLP, hs1]
  have htopF : topN (cvM m₁ q nh (rdW (m.arr64 DLP) 0) (lsCntN b.data (lps + 1) 0) th) DLP =
      topN m DLP + (listN b.data lps).length := by
    rw [← htop1]; unfold topN; rw [hout 0 (.inl (by omega))]
  refine ⟨cvp, hpc, F2.trans (cvM_frame _ _ _ _ _ _), by unfold cvM; exact F8, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htopF, ← hlen]
  · rw [htopF, hsz]; rw [F1, hrdN] at F3; omega
  · intro i h1 h2
    rw [hout i (.inl h2)]
    simp only [wd]; rw [F4 i (by omega) (by rw [hrdN]; omega)]
  · intro i h1 h2
    rw [hout i (.inr h1)]
    simp only [wd]; rw [F4 i (by omega) (by rw [hrdN]; omega)]
  · intro P hP
    have hW := (cvM_recW m₁ q nh (rdW (m.arr64 DLP) 0) (lsCntN b.data (lps + 1) 0) th hq3 hq64).shift
      (b := P) (e := q.toNat) (fun j hj => by
        rw [hP _ (.inl ⟨by omega, by omega⟩), aread_apply, wd_some _ _ _ (by rw [hsz]; omega)])
    have e0 := hW.name
    rw [CV.name_toNat, Nat.add_zero] at e0
    have ho : (rdW (m.arr64 DLP) 0 + 1).toNat = topN m DLP + 1 := by
      rw [UInt64.toNat_add, hrdN]; simp; omega
    have hc : (lsCntN b.data (lps + 1) 0).toNat = (listN b.data lps).length := by
      rw [F1]; simp
    have := decCV_ofR (f := fun j => tblW m NID (listN b.data lps)[j]!) e0 n2 hW.lo hW.ll hW.ty y2 (fun j hj => by
      rw [hc] at hj
      have hmem : (listN b.data lps)[j]! ∈ listN b.data lps := by
        rw [getElem!_pos (listN b.data lps) j hj]; exact List.getElem_mem hj
      refine ⟨?_, (tbl_read hD.names _ (F6 _ hmem)).2.1⟩
      rw [ho, hP _ (.inr ⟨by omega, by rw [htopF]; omega⟩), hout _ (.inr (by omega))]
      have := F5 j hj
      rw [hrdN, show 1 + topN m DLP + j = topN m DLP + 1 + j by omega] at this
      simp only [wd]; rw [this, getElem!_pos (listN b.data lps) j hj]; rfl)
    rw [this, hc, range_map_getElem! (listN b.data lps) (fun x => (decI (tblW m NID x) : NIdx))]
    simp only [cvp, decE_eq]

end L.Front.Ind
