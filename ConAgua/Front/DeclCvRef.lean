module

public import ConAgua.Front.ApplyExprRef
public import ConAgua.Front.DeclIface
public import ConAgua.Front.IndRel
import ConAgua.Front.ApplyRecRef
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.ModelGen
import all ConAgua.Front.ApplyDecl
public import ConAgua.Front.ApplyDeclRefine

@[expose] public section

/-!
# A declaration's common data, both outcomes: `decl_cv`, `lp_put`

con-ron's `parseCVD` reads the record's name, its type and its universe parameter names, in that
order (`StateD.name`, `getDeclD`, `levelParams.mapM StateD.name`); each read fails `.invalid` on an
unbound index. `decl_cv` reads by the rejecting `name_get`, `expr_get` and `lp_put` (whose loop
reads each parameter by `name_get`). Each has one unified model and one refinement (`RefC`):

* `lpLoopE_ref`, `lpPut_ref`: an ok run appends the items' name handles to `DLP` and the twin's
  `mapM st.name` over the items is pure (`LpPost`); a failure of class `≠ 0` is that `mapM`
  failing at the first unbound item.
* `declCv_ref`: an ok run is `parseCVD` succeeding with the handles' values (`DeclCvPost`); a
  failure of class `≠ 0` is `parseCVD` failing at the same read.

Then the record `apply_decl` pushes after `decl_cv` and `decl_kind` (`cv_core`,
`declPush_refines`): con-ron's declaration step, with the record appended.
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend (CVRec IdTable DeclRec)
open ConAgua.Front.FieldsLink (CVR DeclR HintsR ItemR ItemsR)
open L.Front.Fields (DFld NONE itemsN listN itemsN_end itemsN_close itemsN_digit itemsN_noprog
  itemsN_other)

set_option experimental.vcgen true

namespace L.Front

/-! ## The unified models -/

/-- **`lp_put`'s unified model**: the loop over the universe parameter list's items, each read by
`name_get`'s unified model. -/
l_model lpPut_specE (p : Prog) (hE : DeclLookups p)
  fns [hE.lp_put ↦ lpPutE]
  specs [nameGet_specE p hE.expr.front n, callW_spec p n "num_end", callW_spec p n "read_nat"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`decl_cv`'s unified model**. -/
l_model declCv_specE (p : Prog) (hE : DeclLookups p)
  fns [hE.decl_cv ↦ declCvE]
  specs [nameGet_specE p hE.expr.front n, exprGet_specE p hE.expr n, lpPut_specE p hE n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## `lp_put` -/

/-- **What `lp_put`'s loop gives on an ok run**, from position `i` with `cnt` names written above
`top`, from `m` to `m'` returning `r`: the slice (`ret`), its count the items' (`count`), only `DLP`
written (`frame`), the words below the slice kept (`below`), the items' name handles in it
(`items`), the new top (`newTop`), and the twin's `mapM st.name` over the items is pure
(`twin`). -/
structure LpPost (b : Array UInt8) (st : StateD) (m : Mem) (top i cnt : Word) (r : List Word)
    (m' : Mem) : Prop where
  ret : r = [top, lsCntN b i cnt]
  count : (lsCntN b i cnt).toNat = cnt.toNat + (itemsN b i).length
  frame : MemFrame [DLP] [] m m'
  room : 1 + top.toNat + (lsCntN b i cnt).toNat ≤ (m.arr64 DLP).size
  below : ∀ j, 0 < j → j < 1 + top.toNat + cnt.toNat → (m'.arr64 DLP)[j]? = (m.arr64 DLP)[j]?
  items : ∀ k (hk : k < (itemsN b i).length),
    (m'.arr64 DLP)[1 + top.toNat + cnt.toNat + k]? = some (tblW m NID (itemsN b i)[k])
  newTop : (m'.arr64 DLP)[0]? = some (top + lsCntN b i cnt)
  twin : ∀ ns, ItemsR (itemsN b i) ns →
    ns.mapM st.name = pure ((itemsN b i).map fun x => decI (tblW m NID x))
  bound : ∀ x ∈ itemsN b i, tblOK m NID x = true
  bytes : m'.arr8 IN = m.arr8 IN

/-- What `decl_cv` and the inductive install read of the front's state: the name and expression tables, `DLP`'s size and
top. (Unlike `StateDR` it survives the writes of the block's pointers below the top.) -/
structure LkR (m : Mem) (st : StateD) : Prop where
  names : TblR m NID st.names
  exprs : TblR m EID st.exprs
  psize : (m.arr64 DLP).size < 2 ^ 63
  ptop : L.Front.Ind.topN m DLP + 1 ≤ (m.arr64 DLP).size

theorem StateDR.lkR {m : Mem} {st : StateD} (h : StateDR m st) : LkR m st :=
  ⟨h.names, h.exprs, h.decls.psize, h.decls.ptop⟩

theorem LkR.frame {m m' : Mem} {st : StateD} (h : LkR m st) (hf : MemFrame [DLP] [] m m')
    (ht : L.Front.Ind.topN m' DLP + 1 ≤ (m'.arr64 DLP).size) : LkR m' st :=
  ⟨h.names.frame hf (.inl rfl) (by simp [DLP, idArrs, NID, LID, EID, NIDS, LIDS, EIDS]) (by simp),
    h.exprs.frame hf (.inr (.inr rfl)) (by simp [DLP, idArrs, NID, LID, EID, NIDS, LIDS, EIDS]) (by simp), by rw [hf.size]; exact h.psize,
    ht⟩

section lp
variable {b : Array UInt8} {st : StateD} {m : Mem} {top i cnt : Word}

/-- The loop's end (`]`, the input's end, a digit run that does not advance): the top written. -/
theorem LpPost.fin (hc : lsCntN b i cnt = cnt) (hi : itemsN b i = [])
    (hr : 1 + top.toNat + cnt.toNat ≤ (m.arr64 DLP).size) :
    LpPost b st m top i cnt [top, cnt] (m.set64 DLP 0 (top + cnt)) := by
  obtain ⟨f1, f3, f4⟩ := lp_fin m top cnt hr
  refine ⟨by rw [hc], by simp [hc, hi], f1, by rw [hc]; exact hr, fun j hj _ => f3 j hj,
    fun k hk => by simp [hi] at hk, by rw [hc]; exact f4, fun ns hns => ?_, by simp [hi], rfl⟩
  rw [hi] at hns ⊢
  cases ns with
  | nil => rfl
  | cons _ _ => exact hns.elim

/-- One item copied: the name handle `tblW m NID x` written at `1 + top + cnt`, then the rest of
the loop from `e`. -/
theorem LpPost.step {e x : Word} {r : List Word} {m' : Mem} (hT : TblR m NID st.names)
    (hs : (m.arr64 DLP).size < 2 ^ 63) (hr : 1 + top.toNat + cnt.toNat ≤ (m.arr64 DLP).size)
    (hok : tblOK m NID x = true) (hlt : ¬ m.len64 DLP ≤ 1 + top + cnt)
    (hit : itemsN b i = x :: itemsN b e) (hc : lsCntN b i cnt = lsCntN b e (cnt + 1))
    (h : LpPost b st (m.set64 DLP (1 + top + cnt) (tblW m NID x)) top e (cnt + 1) r m') :
    LpPost b st m top i cnt r m' := by
  have hlen : (m.len64 DLP).toNat = (m.arr64 DLP).size := by
    simp only [Mem.len64]; exact toNat_ofNat_size _ hs
  have htc : (1 + top + cnt).toNat = 1 + top.toNat + cnt.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
  have hlt' := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hlt)
  rw [hlen, htc] at hlt'
  have hc1 : (cnt + 1).toNat = cnt.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hS : TblSame m (m.set64 DLP (1 + top + cnt) (tblW m NID x)) NID :=
    TblSame.of_eq (Mem.arr64_set64_ne _ _ _ _ _ (by decide))
      (Mem.arr64_set64_ne _ _ _ _ _ (by decide)) (Mem.arr64_set64_ne _ _ _ _ _ (by decide))
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := h
  rw [L.Mem.size64_set64] at i4
  refine ⟨by rw [hc]; exact i1, by rw [hc, hit, i2, hc1]; simp; omega,
    (MemFrame.set64 _ _ (by decide) _ _).trans i3, by rw [hc]; exact i4, fun j hj0 hj => ?_, ?_,
    by rw [hc]; exact i7, ?_, ?_, by rw [i10]; rfl⟩
  · rw [i5 j hj0 (by rw [hc1]; omega), arr_set64, htc]
    simp [show 1 + top.toNat + cnt.toNat ≠ j by omega]
  · rw [hit]
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [i5 _ (by omega) (by rw [hc1]; omega), arr_set64, htc]
      simp; omega
    | succ k =>
      simp only [List.getElem_cons_succ]
      have := i6 k (by simpa using hk)
      rw [hc1, tblW_congr hS] at this
      rw [← this]; congr 1; omega
  · rw [hit]
    intro ns hns
    cases ns with
    | nil => exact hns.elim
    | cons U ns =>
      obtain ⟨hU, hns⟩ := hns
      obtain ⟨hg, -, hn⟩ := tbl_read hT x hok
      rw [List.mapM_cons, itemR_eq hU hn, i8 ns hns, (name_rd st _).1 _ hg]
      simp [tblW_congr hS]
  · rw [hit]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hok
    · rw [← tblOK_congr hS]; exact i9 y hy

/-- A position with the same items and count (a byte between items skipped). -/
theorem LpPost.congr {i' : Word} {r : List Word} {m' : Mem} (hi : itemsN b i = itemsN b i')
    (hc : lsCntN b i cnt = lsCntN b i' cnt) (h : LpPost b st m top i' cnt r m') :
    LpPost b st m top i cnt r m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨by rw [hc]; exact h1, by rw [hc, hi]; exact h2, h3, by rw [hc]; exact h4, h5,
    by rw [hi]; exact h6, by rw [hc]; exact h7, by rw [hi]; exact h8, by rw [hi]; exact h9, h10⟩

end lp

section lpRef
variable (p : Prog) (hE : DeclLookups p) (b : Array UInt8) (hb : b.size < 2 ^ 63) (st : StateD)
  (a : AState)
include hE hb

/-- **`lp_put`'s loop, both outcomes**: from position `i`, over the universe parameter list's
items `itemsN b i` (the twin's `levelParams`, `ns`), an ok run is `LpPost`; a reject is the first
item that is unbound (`mapM st.name` fails there). -/
theorem lpLoopE_ref (n : Nat) : ∀ (m : Mem) (i top cnt : Word) (ns : List Nat),
    m.arr8 IN = b → TblR m NID st.names → (m.arr64 DLP).size < 2 ^ 63 →
    1 + top.toNat + cnt.toNat ≤ (m.arr64 DLP).size → ItemsR (itemsN b i) ns →
    RefC (closedNV p _root_.L.Checker.nvFns = true) (lpPutE.loop1 p n m i top cnt)
      (fun x => LpPost b st m top i cnt x.1 x.2) (ErrClaim (ns.mapM st.name) a) := by
  induction n with
  | zero => intro m i top cnt ns _ _ _ _ _; rw [lpPutE.loop1.eq_def]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
  intro m i top cnt ns hm hT hs hr hns
  have hb64 : b.size < 2 ^ 64 := by omega
  have hsz : m.len8 IN = UInt64.ofNat b.size := by unfold Mem.len8; rw [hm]
  have hbyte : ((m.arr8 IN)[i.toNat]?.getD 0).toUInt64 = L.Scan.Utf8.byteW b i := by
    rw [hm]; simp [L.Scan.Utf8.byteW, Array.getD_eq_getD_getElem?]
  rw [lpPutE.loop1.eq_def]
  simp only [↓reduceIte, hsz, hbyte]
  split
  · rename_i hle
    have hlt : ¬ i < UInt64.ofNat b.size := UInt64.not_lt.mpr hle
    exact LpPost.fin (lsCntN_end b i cnt hlt) (itemsN_end b i hlt) hr
  rename_i hlt
  have hlt' : i < UInt64.ofNat b.size := UInt64.not_le.mp hlt
  split
  · rename_i h93
    exact LpPost.fin (lsCntN_close b i cnt hlt' h93) (itemsN_close b i hlt' h93) hr
  rename_i h93
  split
  · rename_i hd
    rcases hc : callW p n "num_end" [i] m with _ | ⟨r, m₁⟩
    · rw [liftE_none, lpPutE.k_num_end.eq_def]; exact fun _ hk => absurd Err.cls_oob hk
    obtain ⟨s1, hs1, hs1m, hr1⟩ := triple_of_callW (L.Scan.Leaves.numEnd_spec p
      hE.expr.skip_digits hE.expr.num_end b hb64 n ⟨m, Locals.init []⟩ hm i (by
        have := L.Scan.lt_of_lt_ofNat hlt'; omega)) hc
    obtain rfl : m₁ = m := by rw [← hs1, hs1m]
    have he : r.headD 0 = UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat) := by rw [hr1]; rfl
    rw [liftE_some, lpPutE.k_num_end.eq_def]
    dsimp only
    by_cases hne : r.headD 0 ≤ i
    · rw [ite_eq_left hne]
      rw [he] at hne
      have hj : ¬ i < UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat) := UInt64.not_lt.mpr hne
      exact LpPost.fin (lsCntN_noprog b i cnt hlt' h93 hd hj) (itemsN_noprog b i hlt' h93 hd hj) hr
    rw [ite_eq_right hne, he]
    rw [he] at hne
    have hj : i < UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat) := UInt64.not_le.mp hne
    have hit := itemsN_digit b i hlt' h93 hd hj
    rcases hc2 : callW p n "read_nat" [i, UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)] m₁
      with _ | ⟨r2, m₂⟩
    · rw [liftE_none, lpPutE.k_read_nat.eq_def]; exact fun _ hk => absurd Err.cls_oob hk
    obtain ⟨s2, hs2, hs2m, hr2⟩ := triple_of_callW (L.Front.Fields.readNat_spec p b hE.expr.read_nat n
      ⟨m₁, Locals.init []⟩ hm i _) hc2
    obtain rfl : m₂ = m₁ := by rw [← hs2, hs2m]
    have hx : r2.headD 0 = L.Front.Fields.rdNatN b i (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)) := by
      rw [hr2]; rfl
    rw [liftE_some, lpPutE.k_read_nat.eq_def]
    dsimp only
    by_cases hN : r2.headD 0 = 18446744073709551615
    · rw [ite_eq_left hN]; exact fun _ hk => absurd (by decide) hk
    rw [ite_eq_right hN, hx]
    rw [hit] at hns
    rcases ns with _ | ⟨U, ns'⟩
    · exact absurd hns id
    obtain ⟨hU, hns'⟩ := hns
    rcases hg : tblGetE m₂ NID R_UNDEFINED_NAME_INDEX
        (L.Front.Fields.rdNatN b i (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat))) with e1 | w
    · -- a reject: the item is unbound
      rw [lpPutE.k_name_get.none]
      intro _ hk
      obtain ⟨rfl, hgn, hne⟩ := hT.getE_rej m₂ NID st.names hg hk
      rw [hU hne] at hgn
      obtain ⟨s, hs'⟩ := (name_rd st U).2 hgn
      rw [List.mapM_cons, hs']
      exact ErrClaim.bind_left (ErrClaim.fail_abort a _ rfl) hk
    obtain ⟨hok, rfl⟩ := tblGetE_ok hg
    by_cases hcap : m₂.len64 DLP ≤ 1 + top + cnt
    · rw [lpPutE.k_name_get.abort1 _ _ _ _ _ _ _ hcap]; exact fun _ hk => absurd (by decide) hk
    rw [lpPutE.k_name_get.arm1 _ _ _ _ _ _ _ hcap]
    have hf := MemFrame.set64 m₂ DLP (by decide) (1 + top + cnt)
      (tblW m₂ NID (L.Front.Fields.rdNatN b i (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat))))
    have hlen : (m₂.len64 DLP).toNat = (m₂.arr64 DLP).size := by
      simp only [Mem.len64]; exact toNat_ofNat_size _ hs
    have hlt2 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hcap)
    rw [hlen, UInt64.toNat_add, UInt64.toNat_add] at hlt2
    have hR := ih _ _ top (cnt + 1) ns' (by rw [Mem.arr8_set64_apply]; exact hm)
      (hT.frame hf (.inl rfl) (by intro x hx; simp at hx; subst hx; decide) (by simp))
      (by rw [L.Mem.size64_set64]; exact hs)
      (by rw [L.Mem.size64_set64, UInt64.toNat_add]; simp at hlt2 ⊢; omega) hns'
    cases hx' : lpPutE.loop1 p n (m₂.set64 DLP (1 + top + cnt)
      (tblW m₂ NID (L.Front.Fields.rdNatN b i (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)))))
      (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)) top (cnt + 1) with
    | ok v =>
      rw [hx'] at hR
      exact LpPost.step hT hs hr hok hcap hit (lsCntN_digit b i cnt hlt' h93 hd hj) hR
    | error e =>
      rw [hx'] at hR
      obtain ⟨hgn, -, hnn⟩ := tbl_read hT _ hok
      intro hG
      rw [List.mapM_cons, (name_rd st U).1 _ (by rw [← hU hnn]; exact hgn), pure_bind]
      exact ErrClaim.bind_left (hR hG)
  · rename_i hd
    exact (ih m (i + 1) top cnt ns hm hT hs hr (by rw [← itemsN_other b i hlt' h93 hd]; exact hns)).mono
      (fun _ h => LpPost.congr (itemsN_other b i hlt' h93 hd) (lsCntN_other b i cnt hlt' h93 hd) h)
      (fun _ _ h => h)

/-- **`lp_put`, both outcomes**: its loop's, from the list's first item, above `DLP`'s top. -/
theorem lpPut_ref (n : Nat) (m : Mem) (v : Word) (ns : List Nat) (hm : m.arr8 IN = b)
    (hD : LkR m st) (hns : ItemsR (listN b v) ns) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (lpPutE p n m v)
      (fun x => LpPost b st m (rdW (m.arr64 DLP) 0) (v + 1) 0 x.1 x.2)
      (ErrClaim (ns.mapM st.name) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [lpPutE]
  split
  · exact fun _ hk => absurd rfl hk
  have hrd : rdW (m.arr64 DLP) 0 = (m.arr64 DLP)[0]?.getD 0 := rfl
  have hptop : ((m.arr64 DLP)[0]?.getD 0).toNat + 1 ≤ (m.arr64 DLP).size := hD.ptop
  exact lpLoopE_ref p hE b hb st a (n + 1) m (v + 1) _ 0 ns hm hD.names hD.psize
    (by rw [hrd]; simp; omega) hns

end lpRef

/-! ## `decl_cv` -/

/-- The common data `parseCVD` returns on fields `f` whose name, type and universe parameters are
bound in `m`'s tables. -/
def cvpOf (b : ByteArray) (m : Mem) (f : DFld) : IConstantVal :=
  ⟨decI (tblW m NID f.name), (listN b.data f.lps).map fun x => decI (tblW m NID x),
    decI (tblW m EID f.type)⟩

/-- **What `decl_cv` gives on an ok run** from `m` to `m'` returning `r`: the name and type
handles and the universe parameters' slice (`ret`), the name and type bound (`name`, `type`),
`lp_put`'s facts (`lp`), and con-ron's `parseCVD` is pure with the common data `cvpOf` (`parse`). -/
structure DeclCvPost (b : ByteArray) (st : StateD) (m : Mem) (f : DFld) (r : List Word) (m' : Mem) :
    Prop where
  ret : r = [tblW m NID f.name, tblW m EID f.type, rdW (m.arr64 DLP) 0, lsCntN b.data (f.lps + 1) 0]
  name : tblOK m NID f.name = true
  type : tblOK m EID f.type = true
  lp : LpPost b.data st m (rdW (m.arr64 DLP) 0) (f.lps + 1) 0
    [rdW (m.arr64 DLP) 0, lsCntN b.data (f.lps + 1) 0] m'
  parse : ∀ cv, CVR b cv f → parseCVD st cv = pure (cvpOf b m f)

section cv
variable (p : Prog) (hE : DeclLookups p) (bb : ByteArray) (hb : bb.size < 2 ^ 63) (st : StateD)
  (a : AState)
include hE hb

/-- **`decl_cv`, both outcomes**: on fields `f` that con-leche's scanner relates to the common data
`cv` (`CVR`), an ok run is `DeclCvPost`; a reject is the twin's `parseCVD st cv` failing: its name
read, its type read, then its universe parameters' reads. -/
theorem declCv_ref (n : Nat) (m : Mem) (hD : LkR m st) (hm : m.arr8 IN = bb.data) (f : DFld)
    (cv : CVRec) (hcv : CVR bb cv f) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (declCvE p n m f.name f.lps f.type)
      (fun x => DeclCvPost bb st m f x.1 x.2) (ErrClaim (parseCVD st cv) a) := by
  obtain ⟨hn, hl, ht⟩ := hcv
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [declCvE]
  have hpc : parseCVD st cv = (st.name cv.name >>= fun nm => st.expr cv.type >>= fun ty =>
      cv.levelParams.mapM st.name >>= fun lps =>
        pure ({ name := nm, levelParams := lps, type := ty } : IConstantVal)) := rfl
  rcases h1 : tblGetE m NID R_UNDEFINED_NAME_INDEX f.name with e1 | w
  · rw [declCvE.k_name_get]
    intro _ hk
    obtain ⟨rfl, hg, hne⟩ := hD.names.getE_rej m NID st.names h1 hk
    rw [hn hne] at hg
    obtain ⟨s, hs⟩ := (name_rd st _).2 hg
    rw [hpc, hs]
    exact ErrClaim.bind_left (ErrClaim.fail_abort a _ rfl) hk
  obtain ⟨hokN, rfl⟩ := tblGetE_ok h1
  simp only [declCvE.k_name_get]
  rcases h2 : tblGetE m EID R_UNDEFINED_EXPR_INDEX f.type with e2 | w'
  · rw [declCvE.k_expr_get]
    intro _ hk
    obtain ⟨rfl, hg, hne⟩ := hD.exprs.getE_rej m EID st.exprs h2 hk
    rw [ht hne] at hg
    obtain ⟨s, hs⟩ := (expr_rd st _).2 hg
    obtain ⟨hgn, -, hnn⟩ := tbl_read hD.names _ hokN
    rw [hpc, (name_rd st _).1 _ (by rw [itemR_eq hn hnn]; exact hgn), pure_bind, hs]
    exact ErrClaim.bind_left (ErrClaim.fail_abort a _ rfl) hk
  obtain ⟨hokT, rfl⟩ := tblGetE_ok h2
  simp only [declCvE.k_expr_get]
  obtain ⟨hgn, -, hnn⟩ := tbl_read hD.names _ hokN
  obtain ⟨hgt, -, hnt⟩ := tbl_read hD.exprs _ hokT
  have hL := lpPut_ref p hE bb.data hb st a n m f.lps cv.levelParams hm hD hl
  rcases h : lpPutE p n m f.lps with e | ⟨r, m₁⟩
  · rw [h] at hL; rw [declCvE.k_lp_put.none]
    intro hG
    rw [hpc, (name_rd st _).1 _ (by rw [itemR_eq hn hnn]; exact hgn), pure_bind,
      (expr_rd st _).1 _ (by rw [itemR_eq ht hnt]; exact hgt), pure_bind]
    exact ErrClaim.bind_left (hL hG)
  rw [h] at hL
  replace hL : LpPost bb.data st m (rdW (m.arr64 DLP) 0) (f.lps + 1) 0 r m₁ := hL
  obtain rfl := hL.ret
  simp only [declCvE.k_lp_put, RefC_ok]
  refine ⟨rfl, hokN, hokT, hL, fun cv' ⟨hn', hl', ht'⟩ => ?_⟩
  simp [parseCVD, StateD.name, getDeclD, StateD.expr, itemR_eq hn' hnn, itemR_eq ht' hnt, hgn,
    hgt, hL.twin _ hl', cvpOf, listN]

end cv

/-! ## The record `apply_decl` pushes -/

/-- **The common part**: after `decl_cv` (`m` to `m₁`, `DeclCvPost`) and the push of a record of
kind `k` (`decl_push`, its value word `v` the bound value's handle for kinds `2`‥`4`), the value
is a bound expression for the twin, the arena is kept and the parse state is the twin's with the
record appended. -/
theorem cv_core (b : ByteArray) (m m₁ m' : Mem) (a₀ : AState) (st : StateD) (hA : ArenaD m a₀)
    (hD : StateDR m st) (f : DFld) {r : List Word} (hC : DeclCvPost b st m f r m₁) (k q v : Word)
    (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpu : pushW m₁ k (tblW m NID f.name) (rdW (m.arr64 DLP) 0) (lsCntN b.data (f.lps + 1) 0)
      (tblW m EID f.type) v q f.hn = some m')
    (hv : (k = 2 ∨ k = 3 ∨ k = 4) → tblOK m₁ EID f.value = true ∧ v = tblW m₁ EID f.value) :
    ∃ e : EIdx, ((k = 2 ∨ k = 3 ∨ k = 4) → ∀ vv, ItemR f.value vv → getDeclD st vv = pure e) ∧
      ArenaD m' a₀ ∧
      StateDR m' { st with decls := st.decls.push (declOf k q f.hn (cvpOf b m f) e) } := by
  obtain ⟨-, -, -, ⟨-, F1, F2, F3, F4, F5, F7, -⟩, -⟩ := hC
  simp only [UInt64.toNat_zero, Nat.add_zero] at F1 F3 F4 F5
  have hxs : itemsN b.data (f.lps + 1) = listN b.data f.lps := rfl
  rw [hxs] at F1 F5
  have hDR := hD.decls
  have hrd : rdW (m.arr64 DLP) 0 = (m.arr64 DLP)[0]?.getD 0 := rfl
  have hP1 : ∀ B : TieredArray, B ≠ DLP → B ≠ CTL → m₁.arr64 B = m.arr64 B := fun B hB hC =>
    F2.1 B (by simpa using hB) hC
  have hT : TblSame m m₁ EID := TblSame.of_frameD F2 (.inr (.inr rfl)) (by simp [DLP, EID])
    (by simp [DLP, EID, spArr, NID, LID, EIDS]) (by simp) (by simp)
  let e : EIdx := decI (tblW m EID f.value)
  have hds : (m₁.arr64 DECL).size < 2 ^ 63 := by rw [hP1 DECL (by decide) (by decide)]; exact hDR.dsize
  have hcnt : rdW (m₁.arr64 DECL) 0 = rdW (m.arr64 DECL) 0 := by rw [hP1 DECL (by decide) (by decide)]
  obtain ⟨G1, G2, G3, G4, G5, w0, w1, w2, w3, w4, w5, w6, w7⟩ :=
    pushW_facts m₁ m' _ _ _ _ _ _ _ _ _ hcnt hpu hds
  have hcn' : (rdW (m.arr64 DECL) 0).toNat = st.decls.size := hDR.count
  have hm'P : m'.arr64 DLP = m₁.arr64 DLP := G1.1 DLP (by simp) (by decide)
  have hm'D : m₁.arr64 DECL = m.arr64 DECL := hP1 DECL (by decide) (by decide)
  have hv' : (k = 2 ∨ k = 3 ∨ k = 4) → v = tblW m EID f.value ∧ tblOK m EID f.value = true :=
    fun h234 => by
      obtain ⟨hok, rfl⟩ := hv h234
      exact ⟨tblW_congr hT _, by rw [← tblOK_congr hT]; exact hok⟩
  refine ⟨e, fun h234 vv hvv => ?_, ?_, ?_⟩
  · obtain ⟨-, hvok⟩ := hv' h234
    obtain ⟨hge, -, hne⟩ := tbl_read hD.exprs _ hvok
    simp [getDeclD, StateD.expr, itemR_eq hvv hne, hge, e]
  · -- `ArenaD`: only `DLP` and `DECL` changed
    have hf : MemFrame [DLP, DECL] [] m m' :=
      (F2.mono (by simp) (by simp)).trans (G1.mono (by simp) (by simp))
    exact ⟨ArenaR.frame_ext _ _ (by simp [DLP, DECL]) (by simp) _ _ hf _ hA.base,
      DerR.frameT hf (by simp [DLP, DECL]) hA.der⟩
  · -- `StateDR`
    have hf : MemFrame [DLP, DECL] [] m m' :=
      (F2.mono (by simp) (by simp)).trans (G1.mono (by simp) (by simp))
    have htc : (rdW (m.arr64 DLP) 0 + lsCntN b.data (f.lps + 1) 0).toNat =
        (rdW (m.arr64 DLP) 0).toNat + (lsCntN b.data (f.lps + 1) 0).toNat := by
      have := hDR.psize
      rw [UInt64.toNat_add]; simp; omega
    have hc1 : (rdW (m.arr64 DECL) 0 + 1).toNat = (rdW (m.arr64 DECL) 0).toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hP0 : (m'.arr64 DLP)[0]?.getD 0 = rdW (m.arr64 DLP) 0 + lsCntN b.data (f.lps + 1) 0 := by
      rw [hm'P, F7]; rfl
    have hD0 : (m'.arr64 DECL)[0]?.getD 0 = rdW (m.arr64 DECL) 0 + 1 := by rw [G4]; rfl
    refine ⟨hD.names.frame hf (.inl rfl) (by simp [DLP, DECL, idArrs, NID, LID, EID, NIDS, LIDS, EIDS]) (by simp),
      hD.levels.frame hf (.inr (.inl rfl)) (by simp [DLP, DECL, idArrs, NID, LID, EID, NIDS, LIDS, EIDS]) (by simp),
      hD.exprs.frame hf (.inr (.inr rfl)) (by simp [DLP, DECL, idArrs, NID, LID, EID, NIDS, LIDS, EIDS]) (by simp), ?_,
      by rw [hf.size, hf.size]; exact hD.ifs⟩
    rw [hcn'] at G3
    refine DeclsF.push _ _ _ _ _ _ hDR (by rw [G1.size, hm'D]) (by rw [hm'P, F2.size])
      (by rw [hD0, hc1, hcn']) (by rw [← hm'D]; omega)
      (by rw [hP0, htc, ← hrd]; omega) (by rw [hP0, htc]; omega)
      (fun j hj0 hj => by rw [G5 j hj0 (by rw [hcn']; exact hj), hm'D])
      (fun j hj0 hj => by rw [hm'P]; exact F4 j hj0 (by rw [hrd]; omega)) ?_
      (fun _ _ e => by unfold declOf at e; repeat (first | (split at e; · cases e) | cases e))
    -- the new record
    have hlist : (sliceL (m'.arr64 DLP) (1 + (rdW (m.arr64 DLP) 0).toNat)
        (lsCntN b.data (f.lps + 1) 0).toNat).map decI = (cvpOf b m f).levelParams := by
      rw [hm'P]
      simp only [cvpOf, sliceL, List.map_ofFn]
      apply List.ext_getElem
      · simp [F1]
      · intro k hk1 hk2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp]
        rw [F5 k (by simpa [F1] using hk1)]
        rfl
    have hCV : CVAt (m'.arr64 DECL) (m'.arr64 DLP) st.decls.size (cvpOf b m f) := by
      rw [← hcn']
      refine ⟨by rw [w1]; rfl, by rw [w4]; rfl, ?_, by rw [w2, w3]; exact hlist⟩
      rw [w2, w3, hP0, htc]; exact Nat.le_refl _
    rw [← hcn'] at hCV ⊢
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by rw [w0], hCV⟩
    · obtain ⟨hve, -⟩ := hv' (.inl rfl)
      exact ⟨by rw [w0], hCV, by rw [w5, hve], by rw [w6, w7]⟩
    · obtain ⟨hve, -⟩ := hv' (.inr (.inl rfl))
      exact ⟨by rw [w0], hCV, by rw [w5, hve]⟩
    · obtain ⟨hve, -⟩ := hv' (.inr (.inr rfl))
      exact ⟨by rw [w0], hCV, by rw [w5, hve]⟩
    · exact ⟨by rw [w0], hCV, by rw [w6]⟩

/-- **The record `apply_decl` pushes refines con-ron's declaration step**: on fields `f` that
con-leche's scanner relates to the declaration record `d` (`DeclR`), after `decl_cv`
(`DeclCvPost`), `decl_kind`'s `(k, q)` and the push of the record, con-ron's
`applyRecord st (.decl d)` is `pure (.inl st')` (no interning, no verdict), with `ArenaD` of the
same arena state and `StateDR m' st'` (the ok half of `applyDecl_ref`). -/
theorem declPush_refines (b : ByteArray) (m m₁ m' : Mem) (a₀ : AState) (st : StateD)
    (hA : ArenaD m a₀) (hD : StateDR m st) (f : DFld) (d : DeclRec) (hE : DeclR b d f) {k q v : Word}
    {r : List Word} (hC : DeclCvPost b st m f r m₁) (hks : DeclKindOk f.pl f.hk f.hn f.flag k q)
    (hpu : pushW m₁ k (tblW m NID f.name) (rdW (m.arr64 DLP) 0) (lsCntN b.data (f.lps + 1) 0)
      (tblW m EID f.type) v q f.hn = some m')
    (hv : (k = 2 ∨ k = 3 ∨ k = 4) → tblOK m₁ EID f.value = true ∧ v = tblW m₁ EID f.value) :
    ∃ st', applyRecord st (.decl d) = pure (.inl st') ∧ ArenaD m' a₀ ∧ StateDR m' st' := by
  have hk5 := hks.k5
  obtain ⟨e, hge, hA', hD'⟩ := cv_core b m m₁ m' a₀ st hA hD f hC k q v hk5 hpu hv
  cases d with
  | ax cv u =>
    obtain ⟨hpl, hcv, hfl⟩ := hE
    have hpc := hC.parse cv hcv
    rcases hks with ⟨-, h0, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      (try (rw [hpl] at h1; exact absurd h1 (by decide)))
    have hu : u = false := by cases u <;> simp_all
    subst hu
    refine ⟨_, ?_, hA', hD'⟩
    simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf]
  | defn cv v hints safety =>
    obtain ⟨hpl, hcv, hvv, hh, hsf⟩ := hE
    have hpc := hC.parse cv hcv
    rcases hks with ⟨h1, -⟩ | ⟨-, h0, rfl, rfl, hk0, hk3, hkn⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      (try (rw [hpl] at h1; exact absurd h1 (by decide)))
    have hs := hsf h0
    subst hs
    have hg := hge (.inl rfl) v hvv
    refine ⟨_, ?_, hA', hD'⟩
    cases hints with
    | «abbrev» =>
      simp only [HintsR] at hh
      simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, hg, hintW, hh]
    | «opaque» =>
      simp only [HintsR] at hh
      simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, hg, hintW, hh]
    | regular n =>
      obtain ⟨h3, hn⟩ := hh
      have : f.hn ≠ NONE := fun h' => hkn ⟨h3, h'⟩
      simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, hg, hintW, h3,
        itemR_eq hn this]
  | thm cv v =>
    obtain ⟨hpl, hcv, hvv⟩ := hE
    have hpc := hC.parse cv hcv
    rcases hks with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      (try (rw [hpl] at h1; exact absurd h1 (by decide)))
    have hg := hge (.inr (.inl rfl)) v hvv
    refine ⟨_, ?_, hA', hD'⟩
    simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, hg]
  | opaq cv v u =>
    obtain ⟨hpl, hcv, hvv, hfl⟩ := hE
    have hpc := hC.parse cv hcv
    rcases hks with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h0, rfl⟩ | ⟨h1, -⟩ <;>
      (try (rw [hpl] at h1; exact absurd h1 (by decide)))
    have hu : u = false := by cases u <;> simp_all
    subst hu
    have hg := hge (.inr (.inr rfl)) v hvv
    refine ⟨_, ?_, hA', hD'⟩
    simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, hg]
  | quot cv kind =>
    obtain ⟨hpl, hcv, hq⟩ := hE
    have hpc := hC.parse cv hcv
    rcases hks with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, rfl, rfl, hf0, hf4⟩ <;>
      (try (rw [hpl] at h1; exact absurd h1 (by decide)))
    obtain ⟨q1, q2, q3, q4⟩ := hq
    refine ⟨_, ?_, hA', hD'⟩
    have hf : f.flag = 1 ∨ f.flag = 2 ∨ f.flag = 3 ∨ f.flag = 4 := by
      have := UInt64.le_iff_toNat_le.mp hf4
      have h0 : f.flag.toNat ≠ 0 := fun h' => hf0 (UInt64.toNat_inj.mp (by simpa using h'))
      have : f.flag.toNat = 1 ∨ f.flag.toNat = 2 ∨ f.flag.toNat = 3 ∨ f.flag.toNat = 4 := by
        simp at this; omega
      rcases this with h | h | h | h
      · exact .inl (UInt64.toNat_inj.mp (by simpa using h))
      · exact .inr (.inl (UInt64.toNat_inj.mp (by simpa using h)))
      · exact .inr (.inr (.inl (UInt64.toNat_inj.mp (by simpa using h))))
      · exact .inr (.inr (.inr (UInt64.toNat_inj.mp (by simpa using h))))
    rcases hf with h' | h' | h' | h'
    · rw [q1 h']; simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, quotW, h']
    · rw [q2 h']; simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, quotW, h']
    · rw [q3 h']; simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, quotW, h']
    · rw [q4 h']; simp [applyRecord, applyDeclD, processLineCoreD, hpc, pushDecl, declOf, quotW, h']
  | ind tys cts rcs =>
    have hpl : f.pl = 25 := hE.1
    rcases hks with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      (rw [hpl] at h1; exact absurd h1 (by decide))

end L.Front
