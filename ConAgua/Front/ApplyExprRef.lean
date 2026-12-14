module

public import ConAgua.Front.ApplyExprRefine
public import ConAgua.Arena.Verdict
public import ConAgua.Checker.NoVerdictFns
import ConAgua.Front.ApplyRecRef
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.ModelGen
import all ConAgua.Front.ApplyExpr

@[expose] public section

/-!
# An expression line, both outcomes: `apply_expr`, `expr_node`, the `node_*`, `ls_put`

The expression table's read and test reject as the twin's `StateD.expr` and `freshExpr` do
(`expr_get`, `expr_fresh`: an undefined or rebound index is `.invalid`), and an expression line
reads names and levels by the rejecting `name_get` and `level_get` (`ApplyRecRef.lean`). Each
function of an expression line that reads a table has a unified model and an error claim (`RefC`,
its ok half `True`: the ok refinement is `applyExprW_refines`'s, through the run): a failure of
class `≠ 0` is the twin's `parseExprEntryD` failing, its lookups in the twin's order (`exprOp`).
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend (ExprRec IdTable IdTable.bound_eq)
open ConAgua.Front.FieldsLink (ExprR ItemR ItemsR)
open L.Front.Fields (Fld NONE itemsN listN itemsN_digit itemsN_other)

set_option experimental.vcgen true

namespace L.Front

/-! ## The unified specs of the expression table's read and test -/

section specs
variable (p : Prog) (hE : ExprLookups p)
include hE

theorem exprGet_specE (n : Nat) (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "expr_get" [i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
       tblGetE s₀.mem EID R_UNDEFINED_EXPR_INDEX i = .ok (r.headD 0);
     fun ε => closedNV p _root_.L.Checker.nvFns = true → ε.cls ≠ 0 →
       tblGetE s₀.mem EID R_UNDEFINED_EXPR_INDEX i = .error ε⦄ :=
  tblGetG_specE p EID "esp_find" _ hE.esp_find (_root_.L.Checker.nv_mem (by decide +kernel)) _
    hE.expr_get n s₀ i

theorem exprFresh_specE (n : Nat) (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "expr_fresh" [i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
       tblFreshE s₀.mem EID R_EXPRESSION_INDEX_IS i = .ok (r.headD 0);
     fun ε => closedNV p _root_.L.Checker.nvFns = true → ε.cls ≠ 0 →
       tblFreshE s₀.mem EID R_EXPRESSION_INDEX_IS i = .error ε⦄ :=
  tblFreshG_specE p EID "esp_find" _ hE.esp_find (_root_.L.Checker.nv_mem (by decide +kernel)) _
    hE.expr_fresh n s₀ i

end specs

/-! ## The unified models -/

/-- **`node_bin`'s unified model**: the reads by their unified models, the node's interning
(outside the verdict closure) lifted. -/
l_model nodeBin_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.node_bin ↦ nodeBinE]
  specs [exprGet_specE p hE n, callW_spec p n "mk_app", callW_spec p n "mk_lam",
    callW_spec p n "mk_forall"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`node_let`'s unified model**. -/
l_model nodeLet_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.node_let ↦ nodeLetE]
  specs [exprGet_specE p hE n, callW_spec p n "mk_let"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`node_proj`'s unified model**. -/
l_model nodeProj_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.node_proj ↦ nodeProjE]
  specs [nameGet_specE p hE.front n, exprGet_specE p hE n, callW_spec p n "mk_proj"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`ls_put`'s unified model**: the loop over the universe list's items, each read by
`level_get`'s unified model. -/
l_model lsPut_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.ls_put ↦ lsPutE]
  specs [levelGet_specE p hE.front n, callW_spec p n "num_end", callW_spec p n "read_nat"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`node_const`'s unified model**. -/
l_model nodeConst_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.node_const ↦ nodeConstE]
  specs [nameGet_specE p hE.front n, lsPut_specE p hE n, callW_spec p n "intern_ls",
    callW_spec p n "intern_const"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`expr_node`'s unified model**: the nodes that read a table by their unified models, the
others (outside the verdict closure) lifted. -/
l_model exprNode_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.expr_node ↦ exprNodeE]
  specs [levelGet_specE p hE.front n, callW_spec p n "intern_bvar", callW_spec p n "intern_sort",
    nodeBin_specE p hE n, nodeLet_specE p hE n, nodeProj_specE p hE n, nodeConst_specE p hE n,
    callW_spec p n "node_lit", callW_spec p n "node_lit_str", callW_spec p n "node_lit_bytes"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`apply_expr`'s unified model**. -/
l_model applyExpr_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.apply_expr ↦ applyExprE]
  specs [exprFresh_specE p hE n, exprNode_specE p hE n, callW_spec p n "expr_put"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## Reads and tests against the twin's -/

section steps
variable {G : Prop} {a : AState} {k : IdxKind} {m : Mem} {b : ArrId} {t : IdTable (Idx k)}

/-- **A table read against the twin's read of the same index**: a reject is the twin's
`.invalid`, an ok read the twin's value (`rd`: `StateD.name`, `level`, `expr`, as `match`es on
the table). -/
theorem read_ref {γ β : Type} (hT : TblR m b t) {rj i : Word} {I : Nat} (hI : ItemR i I)
    (hrj : rj &&& 3 = 1) (rd : AM (Idx k)) (hrd : ∀ v, t.get? I = some v → rd = pure v)
    (hrd' : t.get? I = none → ∃ s, rd = fail (.invalid s)) {K : Except Err Word → Except Err γ}
    (hK : ∀ e, K (.error e) = .error e) {g : Idx k → AM β}
    (hok : ∀ w, tblOK m b i = true → w = tblW m b i →
      RefC G (K (.ok w)) (fun _ => True) (ErrClaim (g (decI w)) a)) :
    RefC G (K (tblGetE m b rj i)) (fun _ => True) (ErrClaim (rd >>= g) a) := by
  rcases h : tblGetE m b rj i with e | w
  · rw [hK]
    intro _ hk
    obtain ⟨rfl, hg, hne⟩ := hT.getE_rej m b t h hk
    rw [hI hne] at hg
    obtain ⟨s, hs⟩ := hrd' hg
    rw [hs]
    exact ErrClaim.bind_left (ErrClaim.fail_abort a _ (by rw [hrj]; rfl)) hk
  · obtain ⟨hb, rfl⟩ := tblGetE_ok h
    have hg := (hT.read m b t i hb).1
    rw [hI (tblOK_ne_tomb i hb)] at hg
    rw [hrd _ hg, pure_bind]
    exact hok _ hb rfl

/-- **A table test against the twin's test of the same index**: a reject is the twin's
`.invalid` (`StateD.freshName`, `freshLevel`, `freshExpr`). -/
theorem fresh_ref {γ β : Type} (hT : TblR m b t) {rj i : Word} {I : Nat} (hI : ItemR i I)
    (hrj : rj &&& 3 = 1) (fr : AM Unit) (hfr : t.get? I = none → fr = pure ())
    (hfr' : (t.get? I).isSome → ∃ s, fr = fail (.invalid s)) {K : Except Err Word → Except Err γ}
    (hK : ∀ e, K (.error e) = .error e) {g : Unit → AM β}
    (hok : ∀ w, tblFresh m b i = true → I = i.toNat →
      RefC G (K (.ok w)) (fun _ => True) (ErrClaim (g ()) a)) :
    RefC G (K (tblFreshE m b rj i)) (fun _ => True) (ErrClaim (fr >>= g) a) := by
  rcases h : tblFreshE m b rj i with e | w
  · rw [hK]
    intro _ hk
    obtain ⟨rfl, hb, hne⟩ := hT.freshE_rej m b t h hk
    rw [hI hne] at hb
    obtain ⟨s, hs⟩ := hfr' hb
    rw [hs]
    exact ErrClaim.bind_left (ErrClaim.fail_abort a _ (by rw [hrj]; rfl)) hk
  · have hf := tblFreshE_ok h
    have hI' := hI (tblFresh_ne_tomb i hf)
    have hg := hT.fresh m b t i hf
    rw [hI'] at hg
    rw [hfr hg, pure_bind]
    exact hok _ hf hI'.symm

end steps

section twinReads
variable (st : StateD)

theorem name_rd (I : Nat) : (∀ v, st.names.get? I = some v → st.name I = pure v) ∧
    (st.names.get? I = none → ∃ s, st.name I = fail (.invalid s)) :=
  ⟨fun v h => by simp [StateD.name, h], fun h => ⟨_, by simp [StateD.name, h]; rfl⟩⟩

theorem level_rd (I : Nat) : (∀ v, st.levels.get? I = some v → st.level I = pure v) ∧
    (st.levels.get? I = none → ∃ s, st.level I = fail (.invalid s)) :=
  ⟨fun v h => by simp [StateD.level, h], fun h => ⟨_, by simp [StateD.level, h]; rfl⟩⟩

theorem expr_rd (I : Nat) : (∀ v, st.exprs.get? I = some v → st.expr I = pure v) ∧
    (st.exprs.get? I = none → ∃ s, st.expr I = fail (.invalid s)) :=
  ⟨fun v h => by simp [StateD.expr, h], fun h => ⟨_, by simp [StateD.expr, h]; rfl⟩⟩

theorem expr_fr (I : Nat) : (st.exprs.get? I = none → st.freshExpr I = pure ()) ∧
    ((st.exprs.get? I).isSome → ∃ s, st.freshExpr I = fail (.invalid s)) :=
  ⟨fun h => by simp [StateD.freshExpr, IdTable.bound_eq, h],
    fun h => ⟨_, by simp [StateD.freshExpr, IdTable.bound_eq, h]; rfl⟩⟩

end twinReads

/-! ## The claims -/

/-- A continuation that passes a lifted callee's error on and never fails itself fails with class
`0`. -/
theorem liftK_cls0 {α γ : Type} {K : Except Err α → Except Err γ}
    (hK : ∀ ε, K (.error ε) = .error ε) (hok : ∀ v e, K (.ok v) ≠ .error e) (o : Option α) :
    ∀ e, K (liftE o) = .error e → e.cls = 0 := by
  intro e he
  cases o with
  | none => rw [liftE_none, hK] at he; cases he; rfl
  | some v => exact absurd he (hok v e)

section claims
variable (p : Prog) (n : Nat) {m : Mem} {st : StateD} (hD : StateDR m st) (a : AState)
include hD

/-- **`node_bin`'s failures**: its two reads, as the twin's (`exprOp` of an application, a
lambda-expression or a Π-type). -/
theorem nodeBin_ref (k x y : Word) (X Y : Nat) (hx : ItemR x X) (hy : ItemR y Y)
    (mk : EIdx → EIdx → AM EIdx) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (nodeBinE p n m k x y) (fun _ => True)
      (ErrClaim (st.expr X >>= fun f => st.expr Y >>= fun g => mk f g) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [nodeBinE]
  refine read_ref hD.exprs hx rfl _ (expr_rd st X).1 (expr_rd st X).2
    (nodeBinE.k_expr_get.none p n k y m) fun w _ _ => ?_
  simp only [nodeBinE.k_expr_get]
  refine read_ref hD.exprs hy rfl _ (expr_rd st Y).1 (expr_rd st Y).2
    (nodeBinE.k_expr_get_2.none p n k w m) fun w' _ _ => ?_
  have hj : ∀ v e, nodeBinE.k_mk_app p (.ok v) ≠ .error e := fun v e h => by
    simp [nodeBinE.k_mk_app, nodeBinE.j1] at h
  simp only [nodeBinE.k_expr_get_2]
  split
  · exact refC_cls0 (liftK_cls0 (nodeBinE.k_mk_app.none p) hj _)
  split
  · exact refC_cls0 (liftK_cls0 (nodeBinE.k_mk_app.none p) hj _)
  · exact refC_cls0 (liftK_cls0 (nodeBinE.k_mk_app.none p) hj _)

/-- **`node_let`'s failures**: its three reads, as the twin's. -/
theorem nodeLet_ref (x y z : Word) (X Y Z : Nat) (hx : ItemR x X) (hy : ItemR y Y) (hz : ItemR z Z)
    (mk : EIdx → EIdx → EIdx → AM EIdx) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (nodeLetE p n m x y z) (fun _ => True)
      (ErrClaim (st.expr X >>= fun t => st.expr Y >>= fun v => st.expr Z >>= fun d => mk t v d) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [nodeLetE]
  refine read_ref hD.exprs hx rfl _ (expr_rd st X).1 (expr_rd st X).2
    (nodeLetE.k_expr_get.none p n y z m) fun w _ _ => ?_
  simp only [nodeLetE.k_expr_get]
  refine read_ref hD.exprs hy rfl _ (expr_rd st Y).1 (expr_rd st Y).2
    (nodeLetE.k_expr_get_2.none p n z w m) fun w' _ _ => ?_
  simp only [nodeLetE.k_expr_get_2]
  refine read_ref hD.exprs hz rfl _ (expr_rd st Z).1 (expr_rd st Z).2
    (nodeLetE.k_expr_get_3.none p n w w' m) fun w'' _ _ => ?_
  simp only [nodeLetE.k_expr_get_3]
  exact refC_cls0 (liftK_cls0 (nodeLetE.k_mk_let.none p) (fun v e h => by
    simp [nodeLetE.k_mk_let] at h) _)

/-- **`node_proj`'s failures**: its name read, then its expression read, as the twin's. -/
theorem nodeProj_ref (x c z : Word) (X Z : Nat) (hx : ItemR x X) (hz : ItemR z Z)
    (mk : NIdx → EIdx → AM EIdx) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (nodeProjE p n m x c z) (fun _ => True)
      (ErrClaim (st.name X >>= fun t => st.expr Z >>= fun e => mk t e) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [nodeProjE]
  split
  · exact fun _ hk => absurd (by decide) hk
  refine read_ref hD.names hx rfl _ (name_rd st X).1 (name_rd st X).2
    (nodeProjE.k_name_get.none p n c z m) fun w _ _ => ?_
  simp only [nodeProjE.k_name_get]
  refine read_ref hD.exprs hz rfl _ (expr_rd st Z).1 (expr_rd st Z).2
    (nodeProjE.k_expr_get.none p n c w m) fun w' _ _ => ?_
  simp only [nodeProjE.k_expr_get]
  exact refC_cls0 (liftK_cls0 (nodeProjE.k_mk_proj.none p) (fun v e h => by
    simp [nodeProjE.k_mk_proj] at h) _)

end claims

/-! ### `ls_put`: the universe list -/

section ls
variable (p : Prog) (hE : ExprLookups p) (b : Array UInt8) (hb : b.size < 2 ^ 63) (st : StateD)
  (a : AState)
include hE hb

/-- **`ls_put`'s loop fails as the twin's `mapM st.level`**: from position `i`, over the universe
list's items `itemsN b i` (the twin's `us`), a reject is the first item that is unbound. -/
theorem lsLoopE_ref (n : Nat) : ∀ (m : Mem) (i top cnt pt pb : Word) (us : List Nat),
    m.arr8 IN = b → TblR m LID st.levels → ItemsR (itemsN b i) us →
    RefC (closedNV p _root_.L.Checker.nvFns = true) (lsPutE.loop1 p n m i top cnt pt pb)
      (fun _ => True) (ErrClaim (us.mapM st.level) a) := by
  induction n with
  | zero => intro m i top cnt pt pb us _ _ _; rw [lsPutE.loop1.eq_def]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
  intro m i top cnt pt pb us hm hT hus
  have hb64 : b.size < 2 ^ 64 := by omega
  have hsz : m.len8 IN = UInt64.ofNat b.size := by unfold Mem.len8; rw [hm]
  have hbyte : ((m.arr8 IN)[i.toNat]?.getD 0).toUInt64 = L.Scan.Utf8.byteW b i := by
    rw [hm]; simp [L.Scan.Utf8.byteW, Array.getD_eq_getD_getElem?]
  rw [lsPutE.loop1.eq_def]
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
    · rw [liftE_none, lsPutE.k_num_end.none]; exact fun _ hk => absurd Err.cls_oob hk
    obtain ⟨s1, hs1, hs1m, hr⟩ := triple_of_callW (L.Scan.Leaves.numEnd_spec p hE.skip_digits
      hE.num_end b hb64 n ⟨m, Locals.init []⟩ hm i (by
        have := L.Scan.lt_of_lt_ofNat hlt'; omega)) hc
    obtain rfl : m₁ = m := by rw [← hs1, hs1m]
    have he : r.headD 0 = UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat) := by rw [hr]; rfl
    rw [liftE_some, lsPutE.k_num_end.eq_def]
    dsimp only
    by_cases hne : r.headD 0 ≤ i
    · rw [ite_eq_left hne]; trivial
    rw [ite_eq_right hne, he]
    rw [he] at hne
    have hj : i < UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat) := UInt64.not_le.mp hne
    have hit := itemsN_digit b i hlt' h93 hd hj
    rcases hc2 : callW p n "read_nat" [i, UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)] m₁
      with _ | ⟨r2, m₂⟩
    · rw [liftE_none, lsPutE.k_read_nat.eq_def]; exact fun _ hk => absurd Err.cls_oob hk
    obtain ⟨s2, hs2, hs2m, hr2⟩ := triple_of_callW (L.Front.Fields.readNat_spec p b hE.read_nat n
      ⟨m₁, Locals.init []⟩ hm i _) hc2
    obtain rfl : m₂ = m₁ := by rw [← hs2, hs2m]
    have hx : r2.headD 0 = L.Front.Fields.rdNatN b i (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)) := by
      rw [hr2]; rfl
    rw [liftE_some, lsPutE.k_read_nat.eq_def]
    dsimp only
    by_cases hN : r2.headD 0 = 18446744073709551615
    · rw [ite_eq_left hN]; exact fun _ hk => absurd (by decide) hk
    rw [ite_eq_right hN, hx]
    rw [hit] at hus
    rcases us with _ | ⟨U, us'⟩
    · exact absurd hus id
    obtain ⟨hU, hus'⟩ := hus
    rw [List.mapM_cons]
    refine read_ref hT hU rfl _ (level_rd st U).1 (level_rd st U).2
      (lsPutE.k_level_get.none p n top cnt _ pt pb m₂) fun w _ _ => ?_
    by_cases hcap : m₂.len64 (tierA POOL pt) ≤ pb + cnt
    · rw [lsPutE.k_level_get.abort1 _ _ _ _ _ _ _ _ _ hcap]; exact fun _ hk => absurd rfl hk
    rw [lsPutE.k_level_get.arm1 _ _ _ _ _ _ _ _ _ hcap]
    have hpt : tierA POOL pt ≠ (CTL : TieredArray) := by simp [tierA, CTL]
    have hf := MemFrame.set64 m₂ (tierA POOL pt) hpt (pb + cnt) w
    have hR := ih _ _ top (cnt + 1) pt pb us' (by rw [Mem.arr8_set64_apply]; exact hm)
      (hT.frame hf (.inr (.inl rfl)) (by intro x hx; simp at hx; subst hx; simp [idArrs, tierA])
        (by simp)) hus'
    cases hx' : lsPutE.loop1 p n (m₂.set64 (tierA POOL pt) (pb + cnt) w)
      (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)) top (cnt + 1) pt pb with
    | ok v => trivial
    | error e => rw [hx'] at hR; exact fun hG => ErrClaim.bind_left (hR hG)
  · rename_i hd
    rw [itemsN_other b i hlt' h93 hd] at hus
    exact ih m (i + 1) top cnt pt pb us hm hT hus

/-- **`ls_put`'s failures**: its loop's, from the list's first item. -/
theorem lsPut_ref (n : Nat) (m : Mem) (c : Word) (us : List Nat) (hm : m.arr8 IN = b)
    (hT : TblR m LID st.levels) (hus : ItemsR (listN b c) us) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (lsPutE p n m c) (fun _ => True)
      (ErrClaim (us.mapM st.level) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [lsPutE]
  split
  · exact fun _ hk => absurd rfl hk
  exact lsLoopE_ref p hE b hb st a (n + 1) m (c + 1) _ 0 _ _ us hm hT hus

/-- **`node_const`'s failures**: its name read, then its universe list's (`ls_put`), as the
twin's. -/
theorem nodeConst_ref (n : Nat) (m : Mem) (hD : StateDR m st) (hm : m.arr8 IN = b) (x c : Word)
    (X : Nat) (hx : ItemR x X) (us : List Nat) (hus : ItemsR (listN b c) us)
    (mk : NIdx → List LIdx → AM EIdx) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (nodeConstE p n m x c) (fun _ => True)
      (ErrClaim (st.name X >>= fun nm => us.mapM st.level >>= fun ls => mk nm ls) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [nodeConstE]
  refine read_ref hD.names hx rfl _ (name_rd st X).1 (name_rd st X).2
    (nodeConstE.k_name_get.none p n c m) fun w _ _ => ?_
  simp only [nodeConstE.k_name_get]
  have hL := lsPut_ref p hE b hb st a n m c us hm hD.levels hus
  rcases h : lsPutE p n m c with e | ⟨r, m₁⟩
  · rw [h] at hL; rw [nodeConstE.k_ls_put.none]; exact fun hG => ErrClaim.bind_left (hL hG)
  simp only [nodeConstE.k_ls_put]
  refine refC_cls0 fun e he => ?_
  rcases h2 : liftE (callW p n "intern_ls" [r.headD 0, r.tail.headD 0] m₁) with e2 | ⟨r2, m₂⟩
  · rw [h2, nodeConstE.k_intern_ls.none] at he; cases he; exact liftE_cls0 h2
  rw [h2] at he
  simp only [nodeConstE.k_intern_ls] at he
  split at he
  · cases he; rfl
  exact liftK_cls0 (nodeConstE.k_intern_const.none p) (fun v e h => by
    simp [nodeConstE.k_intern_const] at h) _ e he

end ls

section node
variable (p : Prog) (hE : ExprLookups p) (bb : ByteArray) (hb : bb.size < 2 ^ 63) (st : StateD)
  (a : AState)
include hE hb

/-- **`expr_node`'s failures**: on fields `f` that con-leche's scanner relates to the expression
record `r` (`ExprR`), a reject is the twin's node (`exprOp`) failing at its first read that
misses. -/
theorem exprNode_ref (n : Nat) (m : Mem) (hD : StateDR m st) (hm : m.arr8 IN = bb.data) (f : Fld)
    (r : ExprRec) (hR : ExprR bb r f) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (exprNodeE p n m f.pl f.a f.c f.d)
      (fun _ => True) (ErrClaim (exprOp st r) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [exprNodeE]
  have hb' : bb.data.size < 2 ^ 63 := hb
  have lift : ∀ {β : Type} (T : AM β) (o : Option (List Word × Mem)),
      RefC (closedNV p _root_.L.Checker.nvFns = true) (exprNodeE.k_intern_bvar p (liftE o))
        (fun _ => True) (ErrClaim T a) :=
    fun _ o => refC_cls0 (liftK_cls0 (exprNodeE.k_intern_bvar.none p) (fun v e h => by
      simp [exprNodeE.k_intern_bvar] at h) o)
  cases r with
  | bvar k =>
    obtain ⟨hp, -⟩ := hR
    simp only [hp, ↓reduceIte]
    split
    · exact fun _ hk => absurd (by decide) hk
    · exact lift _ _
  | sort u =>
    obtain ⟨hp, hx⟩ := hR
    simp only [hp, ↓reduceIte]
    exact read_ref hD.levels hx rfl _ (level_rd st u).1 (level_rd st u).2
      (exprNodeE.k_level_get.none p n m) fun w _ _ => by
        simp only [exprNodeE.k_level_get]; exact lift _ _
  | app fn x =>
    obtain ⟨hp, hx, hy⟩ := hR
    simp only [hp, ↓reduceIte, true_or]
    exact nodeBin_ref p n hD a _ _ _ _ _ hx hy _
  | lam nm bi ty bd =>
    obtain ⟨hp, hx, hy⟩ := hR
    simp only [hp, ↓reduceIte, true_or, or_true]
    exact nodeBin_ref p n hD a _ _ _ _ _ hx hy _
  | forallE nm bi ty bd =>
    obtain ⟨hp, hx, hy⟩ := hR
    simp only [hp, ↓reduceIte, or_true]
    exact nodeBin_ref p n hD a _ _ _ _ _ hx hy _
  | letE nm ty vl bd nd =>
    obtain ⟨hp, hx, hy, hz⟩ := hR
    simp only [hp, ↓reduceIte]
    exact nodeLet_ref p n hD a _ _ _ _ _ _ hx hy hz _
  | proj tn ix s =>
    obtain ⟨hp, hx, -, hz⟩ := hR
    simp only [hp, ↓reduceIte]
    exact nodeProj_ref p n hD a _ _ _ _ _ hx hz _
  | const nm us =>
    obtain ⟨hp, hx, hus⟩ := hR
    simp only [hp, ↓reduceIte]
    exact nodeConst_ref p hE bb.data hb' st a n m hD hm _ _ _ hx us hus _
  | natVal k =>
    rcases hR with ⟨hp, -⟩ | hp
    · simp only [hp, ↓reduceIte]; exact lift _ _
    · simp only [hp]; exact fun _ hk => absurd rfl hk
  | strVal s =>
    obtain ⟨hp, -⟩ := hR
    simp only [hp, ↓reduceIte]; exact lift _ _
  | byteArrayVal s =>
    obtain ⟨hp, -⟩ := hR
    simp only [hp, ↓reduceIte]; exact lift _ _

/-- **`apply_expr`'s failures**: on fields `f` that con-leche's scanner relates to the expression
record `r` and an index word read for `i`, a reject is the twin's `parseExprEntryD st i r`
failing: its index test, then its node's first read that misses. -/
theorem applyExpr_ref (n : Nat) (m : Mem) (hD : StateDR m st) (hm : m.arr8 IN = bb.data) (f : Fld)
    (i : Nat) (r : ExprRec) (hI : ItemR f.idx i) (hR : ExprR bb r f) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (applyExprE p n m f.pl f.idx f.a f.c f.d)
      (fun _ => True) (ErrClaim (parseExprEntryD st i r) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [applyExprE]
  rw [parseExprEntryD_eq]
  refine fresh_ref hD.exprs hI rfl _ (expr_fr st i).1 (expr_fr st i).2
    (applyExprE.k_expr_fresh.none p n f.pl f.idx f.a f.c f.d m) fun w _ _ => ?_
  simp only [applyExprE.k_expr_fresh]
  have hN := exprNode_ref p hE bb hb st a n m hD hm f r hR
  rcases h : exprNodeE p n m f.pl f.a f.c f.d with e | ⟨h', m₁⟩
  · rw [h] at hN; rw [applyExprE.k_expr_node.none]; exact fun hG => ErrClaim.bind_left (hN hG)
  simp only [applyExprE.k_expr_node]
  split
  · exact fun _ hk => absurd rfl hk
  exact refC_cls0 (liftK_cls0 (applyExprE.k_expr_put.none p) (fun v e h => by
    simp [applyExprE.k_expr_put] at h) _)

end node

end L.Front
