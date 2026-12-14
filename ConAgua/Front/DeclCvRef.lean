module

public import ConAgua.Front.ApplyExprRef
public import ConAgua.Front.ApplyDecl
public import ConAgua.Front.DeclIface
import ConAgua.Front.ApplyRecRef
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.ModelGen
import all ConAgua.Front.ApplyDecl

@[expose] public section

/-!
# A declaration's common data, both outcomes: `decl_cv`, `lp_put`

con-ron's `parseCVD` reads the record's name, its type and its universe parameter names, in that
order (`StateD.name`, `getDeclD`, `levelParams.mapM StateD.name`); each read fails `.invalid` on an
unbound index. `decl_cv` reads by the rejecting `name_get`, `expr_get` and `lp_put` (whose loop
reads each parameter by `name_get`). Each has a unified model and an error claim (`RefC`, its ok
half `True`: the ok refinement is `declCvW_refines`'s, through the run): a failure of class `≠ 0`
is `parseCVD` failing at the same read.
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend (CVRec IdTable)
open ConAgua.Front.FieldsLink (CVR ItemR ItemsR)
open L.Front.Fields (DFld NONE itemsN listN itemsN_digit itemsN_other)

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

/-! ## The claims -/

section lp
variable (p : Prog) (hE : DeclLookups p) (b : Array UInt8) (hb : b.size < 2 ^ 63) (st : StateD)
  (a : AState)
include hE hb

/-- **`lp_put`'s loop fails as the twin's `mapM st.name`**: from position `i`, over the universe
parameter list's items `itemsN b i` (the twin's `levelParams`), a reject is the first item that is
unbound. -/
theorem lpLoopE_ref (n : Nat) : ∀ (m : Mem) (i top cnt : Word) (ns : List Nat),
    m.arr8 IN = b → TblR m NID st.names → ItemsR (itemsN b i) ns →
    RefC (closedNV p _root_.L.Checker.nvFns = true) (lpPutE.loop1 p n m i top cnt)
      (fun _ => True) (ErrClaim (ns.mapM st.name) a) := by
  induction n with
  | zero => intro m i top cnt ns _ _ _; rw [lpPutE.loop1.eq_def]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
  intro m i top cnt ns hm hT hns
  have hb64 : b.size < 2 ^ 64 := by omega
  have hsz : m.len8 IN = UInt64.ofNat b.size := by unfold Mem.len8; rw [hm]
  have hbyte : ((m.arr8 IN)[i.toNat]?.getD 0).toUInt64 = L.Scan.Utf8.byteW b i := by
    rw [hm]; simp [L.Scan.Utf8.byteW, Array.getD_eq_getD_getElem?]
  rw [lpPutE.loop1.eq_def]
  simp only [↓reduceIte, hsz, hbyte]
  split
  · trivial
  rename_i hlt
  have hlt' : i < UInt64.ofNat b.size := UInt64.not_le.mp hlt
  split
  · trivial
  rename_i h93
  split
  · rename_i hd
    rcases hc : callW p n "num_end" [i] m with _ | ⟨r, m₁⟩
    · rw [liftE_none, lpPutE.k_num_end.eq_def]; exact fun _ hk => absurd Err.cls_oob hk
    obtain ⟨s1, hs1, hs1m, hr⟩ := triple_of_callW (L.Scan.Leaves.numEnd_spec p
      hE.expr.skip_digits hE.expr.num_end b hb64 n ⟨m, Locals.init []⟩ hm i (by
        have := L.Scan.lt_of_lt_ofNat hlt'; omega)) hc
    obtain rfl : m₁ = m := by rw [← hs1, hs1m]
    have he : r.headD 0 = UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat) := by rw [hr]; rfl
    rw [liftE_some, lpPutE.k_num_end.eq_def]
    dsimp only
    by_cases hne : r.headD 0 ≤ i
    · rw [ite_eq_left hne]; trivial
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
    rw [List.mapM_cons]
    refine read_ref hT hU rfl _ (name_rd st U).1 (name_rd st U).2
      (lpPutE.k_name_get.none p n top cnt _ m₂) fun w _ _ => ?_
    by_cases hcap : m₂.len64 DLP ≤ 1 + top + cnt
    · rw [lpPutE.k_name_get.abort1 _ _ _ _ _ _ _ hcap]; exact fun _ hk => absurd (by decide) hk
    rw [lpPutE.k_name_get.arm1 _ _ _ _ _ _ _ hcap]
    have hf := MemFrame.set64 m₂ DLP (by decide) (1 + top + cnt) w
    have hR := ih _ _ top (cnt + 1) ns' (by rw [Mem.arr8_set64_apply]; exact hm)
      (hT.frame hf (.inl rfl) (by intro x hx; simp at hx; subst hx; decide) (by simp)) hns'
    cases hx' : lpPutE.loop1 p n (m₂.set64 DLP (1 + top + cnt) w)
      (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)) top (cnt + 1) with
    | ok v => trivial
    | error e => rw [hx'] at hR; exact fun hG => ErrClaim.bind_left (hR hG)
  · rename_i hd
    rw [itemsN_other b i hlt' h93 hd] at hns
    exact ih m (i + 1) top cnt ns hm hT hns

/-- **`lp_put`'s failures**: its loop's, from the list's first item. -/
theorem lpPut_ref (n : Nat) (m : Mem) (v : Word) (ns : List Nat) (hm : m.arr8 IN = b)
    (hT : TblR m NID st.names) (hns : ItemsR (listN b v) ns) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (lpPutE p n m v) (fun _ => True)
      (ErrClaim (ns.mapM st.name) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [lpPutE]
  split
  · exact fun _ hk => absurd rfl hk
  exact lpLoopE_ref p hE b hb st a (n + 1) m (v + 1) _ 0 ns hm hT hns

end lp

section cv
variable (p : Prog) (hE : DeclLookups p) (bb : ByteArray) (hb : bb.size < 2 ^ 63) (st : StateD)
  (a : AState)
include hE hb

/-- **`decl_cv`'s failures**: on fields `f` that con-leche's scanner relates to the common data
`cv` (`CVR`), a reject is the twin's `parseCVD st cv` failing: its name read, its type read, then
its universe parameters' reads. -/
theorem declCv_ref (n : Nat) (m : Mem) (hD : StateDR m st) (hm : m.arr8 IN = bb.data) (f : DFld)
    (cv : CVRec) (hcv : CVR bb cv f) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (declCvE p n m f.name f.lps f.type)
      (fun _ => True) (ErrClaim (parseCVD st cv) a) := by
  obtain ⟨hn, hl, ht⟩ := hcv
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [declCvE]
  show RefC _ _ _ (ErrClaim (st.name cv.name >>= fun nm => st.expr cv.type >>= fun ty =>
    cv.levelParams.mapM st.name >>= fun lps =>
      pure ({ name := nm, levelParams := lps, type := ty } : IConstantVal)) a)
  refine read_ref hD.names hn rfl _ (name_rd st _).1 (name_rd st _).2
    (declCvE.k_name_get.none p n f.lps f.type m) fun w _ _ => ?_
  simp only [declCvE.k_name_get]
  refine read_ref hD.exprs ht rfl _ (expr_rd st _).1 (expr_rd st _).2
    (declCvE.k_expr_get.none p n f.lps w m) fun w' _ _ => ?_
  simp only [declCvE.k_expr_get]
  have hL := lpPut_ref p hE bb.data hb st a n m f.lps cv.levelParams hm hD.names hl
  rcases h : lpPutE p n m f.lps with e | ⟨r, m₁⟩
  · rw [h] at hL; rw [declCvE.k_lp_put.none]; exact fun hG => ErrClaim.bind_left (hL hG)
  · simp only [declCvE.k_lp_put]; trivial

end cv

end L.Front
