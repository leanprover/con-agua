module

public import ConAgua.Front.ApplyExprRefine
public import ConAgua.Arena.Verdict
public import ConAgua.Checker.NoVerdictFns
public import ConAgua.Front.ApplyRecRef
import ConAgua.Checker.NoVerdictTree
import ConAgua.Front.NatDecBigVal
import ConAgua.Front.UnescapeLink
import ConAgua.L.ModelGen
import all ConAgua.Front.ApplyExpr

@[expose] public section

/-!
# An expression line, both outcomes: `apply_expr`, `expr_node`, the `node_*`, `ls_put`

The expression table's read and test reject as the twin's `StateD.expr` and `freshExpr` do
(`expr_get`, `expr_fresh`: an undefined or rebound index is `.invalid`), and an expression line
reads names and levels by the rejecting `name_get` and `level_get` (`ApplyRecRef.lean`). Each
function of an expression line that reads a table has one model, a unified one, and one refinement
for both outcomes (`RefE`): an ok run is the twin's ok run with the memory related to its states
after (`NodePost`, `LsPost`, `EntryPost`), a failure of class `≠ 0` is the twin's `parseExprEntryD`
failing, its lookups in the twin's order (`exprOp`). Callees outside the verdict closure are lifted
by their `Option` models (`mkAppW`, `ceinternW`, `tblPutW`, …), or, where the spec needs a fact of
the caller's state (`intern_ls`, the literals, `num_end`, `read_nat`), read through their runs
(`callW`) and their specs applied in the refinement.
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend (ExprRec IdTable IdTable.bound_eq scanQuotedHex ScanRes)
open ConAgua.Front.FieldsLink (ExprR ItemR ItemsR NatValR StrR HexR)
open L.Front.Fields (Fld NONE itemsN listN itemsN_digit itemsN_other itemsN_end itemsN_close
  itemsN_noprog)
open L.Front.Unescape (strPutEscW)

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
(outside the verdict closure) by its `Option` model. -/
l_model nodeBin_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.node_bin ↦ nodeBinE]
  specs [exprGet_specE p hE n,
    mkApp_spec p hE.der_b hE.app_find hE.app_push hE.intern_app hE.mk_app n,
    mkLam_spec p hE.der_b hE.lam_find hE.lam_push hE.intern_lam hE.mk_lam n,
    mkForall_spec p hE.der_b hE.forall_find hE.forall_push hE.intern_forall hE.mk_forall n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`node_let`'s unified model**. -/
l_model nodeLet_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.node_let ↦ nodeLetE]
  specs [exprGet_specE p hE n,
    mkLet_spec p hE.der_b hE.letE_find hE.letE_push hE.intern_letE hE.mk_let n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`node_proj`'s unified model**. -/
l_model nodeProj_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.node_proj ↦ nodeProjE]
  specs [nameGet_specE p hE.front n, exprGet_specE p hE n,
    mkProj_spec p hE.der_b hE.proj_find hE.proj_push hE.intern_proj hE.mk_proj n]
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
    internConst_spec p hE.const_find hE.const_push hE.intern_const n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`expr_node`'s unified model**: the nodes that read a table by their unified models, the
others (outside the verdict closure) lifted. -/
l_model exprNode_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.expr_node ↦ exprNodeE]
  specs [levelGet_specE p hE.front n,
    internBVar_spec p hE.bvar_find hE.bvar_push hE.intern_bvar n,
    internSort_spec p hE.sort_find hE.sort_push hE.intern_sort n,
    nodeBin_specE p hE n, nodeLet_specE p hE n, nodeProj_specE p hE n, nodeConst_specE p hE n,
    callW_spec p n "node_lit", callW_spec p n "node_lit_str", callW_spec p n "node_lit_bytes"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`apply_expr`'s unified model**. -/
l_model applyExpr_specE (p : Prog) (hE : ExprLookups p)
  fns [hE.apply_expr ↦ applyExprE]
  specs [exprFresh_specE p hE n, exprNode_specE p hE n, exprPut_spec p hE n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## Reads and tests against the twin's -/

section steps
variable {G : Prop} {a : AState} {k : IdxKind} {m : Mem} {b : ArrId} {t : IdTable (Idx k)}

/-- **A table read against the twin's read of the same index**, as a claim: a reject is the twin's
`.invalid`, an ok read continues with the twin's value (`rd`: `StateD.name`, `level`, `expr`, as
`match`es on the table). -/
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

/-- **A table read against the twin's read of the same index, both outcomes** (`read_ref`'s
refinement): an ok read runs the twin's continuation on the twin's value. -/
theorem readE_ref {γ β : Type} {R : γ → β → AState → Prop} (hT : TblR m b t) {rj i : Word} {I : Nat}
    (hI : ItemR i I) (hrj : rj &&& 3 = 1) (rd : AM (Idx k))
    (hrd : ∀ v, t.get? I = some v → rd = pure v)
    (hrd' : t.get? I = none → ∃ s, rd = fail (.invalid s)) {K : Except Err Word → Except Err γ}
    (hK : ∀ e, K (.error e) = .error e) {g : Idx k → AM β}
    (hok : ∀ w, tblOK m b i = true → w = tblW m b i → RefE G (K (.ok w)) (g (decI w)) a R) :
    RefE G (K (tblGetE m b rj i)) (rd >>= g) a R := by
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

/-- **A table test against the twin's test of the same index, both outcomes**: a reject is the
twin's `.invalid` (`StateD.freshName`, `freshLevel`, `freshExpr`). -/
theorem freshE_ref {γ β : Type} {R : γ → β → AState → Prop} (hT : TblR m b t) {rj i : Word}
    {I : Nat} (hI : ItemR i I) (hrj : rj &&& 3 = 1) (fr : AM Unit)
    (hfr : t.get? I = none → fr = pure ())
    (hfr' : (t.get? I).isSome → ∃ s, fr = fail (.invalid s)) {K : Except Err Word → Except Err γ}
    (hK : ∀ e, K (.error e) = .error e) {g : Unit → AM β}
    (hok : ∀ w, tblFresh m b i = true → I = i.toNat → RefE G (K (.ok w)) (g ()) a R) :
    RefE G (K (tblFreshE m b rj i)) (fr >>= g) a R := by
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

/-! ## What a node leaves -/

/-- **After an expression node**: the memory `v.2` is related to the twin's arena state `a'` by
`ArenaD` and to the parse state `st` (unchanged) by `StateDR`, the twin's node `e` is the handle
`v.1`, the mode is kept, and `DECL`, `DLP` are unchanged. -/
structure NodePost (st : StateD) (m : Mem) (v : Word × Mem) (e : EIdx) (a' : AState) : Prop where
  arena : ArenaD v.2 a'
  res : e = decI v.1
  state : StateDR v.2 st
  mode : ModeOK v.2
  dk : DK m v.2

/-- An interned node: the twin's ok run. -/
theorem node_leaf {G : Prop} {st : StateD} {m m₁ : Mem} {a : AState} {T : AM EIdx} {w : Word}
    (hok : AM.ok T a) (hA : ArenaD m₁ (AM.st T a)) (hres : AM.res T a = decI w)
    (hD : StateDR m₁ st) (hmo : ModeOK m₁) (hdk : DK m m₁) :
    RefE G (.ok (w, m₁)) T a (NodePost st m) :=
  ⟨_, _, AM.run_of_ok T a hok, ⟨hA, hres, hD, hmo, hdk⟩⟩

/-- The node of `node_bin`'s kind `k` (`10` application, `11` lambda-expression, else Π-type). -/
def binV (k : Word) (f g : EIdx) : ENodeView :=
  if k = 10 then .app f g else if k = 11 then .lam f g else .forallE f g

/-! ## The nodes that read a table -/

section claims
variable (p : Prog) {m : Mem} {st : StateD} (hD : StateDR m st) (a : AState) (hA : ArenaD m a)
  (hmode : ModeOK m)
include hD hA hmode

/-- **`node_bin(k, x, y)` refines the twin's binary node, both outcomes**: its two reads, as the
twin's, then the node interned (`exprOp` of an application, a lambda-expression or a Π-type). -/
theorem nodeBin_ref (k x y : Word) (X Y : Nat) (hx : ItemR x X) (hy : ItemR y Y) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (nodeBinE p m k x y)
      (st.expr X >>= fun f => st.expr Y >>= fun g => internE (binV k f g)) a (NodePost st m) := by
  simp only [nodeBinE]
  refine readE_ref hD.exprs hx rfl _ (expr_rd st X).1 (expr_rd st X).2
    (nodeBinE.k_expr_get.none p k y m) fun w hw hw' => ?_
  subst hw'
  simp only [nodeBinE.k_expr_get]
  refine readE_ref hD.exprs hy rfl _ (expr_rd st Y).1 (expr_rd st Y).2
    (nodeBinE.k_expr_get_2.none p k _ m) fun w' hw2 hw2' => ?_
  subst hw2'
  simp only [nodeBinE.k_expr_get_2]
  split
  · rename_i hk
    rcases hI : mkAppW m (tblW m EID x) (tblW m EID y) with _ | ⟨r, m₁⟩
    · exact RefE.of_cls0 Err.cls_oob
    obtain ⟨h1, h2, h3⟩ := mkApp_ok m a hA _ _ _ _ hI
    simp only [liftE_some, nodeBinE.k_mk_app, nodeBinE.j1, binV, hk, ↓reduceIte]
    exact node_leaf h1 h2 h3 (hD.above (mkAppW_above hI)) (mkAppW_mode hI hmode)
      (DK.ofAbove (mkAppW_above hI))
  split
  · rename_i hk10 hk
    rcases hI : mkLamW m (tblW m EID x) (tblW m EID y) with _ | ⟨r, m₁⟩
    · exact RefE.of_cls0 Err.cls_oob
    obtain ⟨h1, h2, h3⟩ := mkLam_ok m a hA _ _ _ _ hI
    simp only [liftE_some, nodeBinE.k_mk_app, nodeBinE.j1, binV, hk, ↓reduceIte]
    exact node_leaf h1 h2 h3 (hD.above (mkLamW_above hI)) (mkLamW_mode hI hmode)
      (DK.ofAbove (mkLamW_above hI))
  · rename_i hk10 hk
    rcases hI : mkForallW m (tblW m EID x) (tblW m EID y) with _ | ⟨r, m₁⟩
    · exact RefE.of_cls0 Err.cls_oob
    obtain ⟨h1, h2, h3⟩ := mkForall_ok m a hA _ _ _ _ hI
    simp only [liftE_some, nodeBinE.k_mk_app, nodeBinE.j1, binV, hk10, hk, ↓reduceIte]
    exact node_leaf h1 h2 h3 (hD.above (mkForallW_above hI)) (mkForallW_mode hI hmode)
      (DK.ofAbove (mkForallW_above hI))

/-- **`node_let(x, y, z)` refines the twin's `letE` node, both outcomes**: its three reads, as the
twin's, then the node interned. -/
theorem nodeLet_ref (x y z : Word) (X Y Z : Nat) (hx : ItemR x X) (hy : ItemR y Y) (hz : ItemR z Z) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (nodeLetE p m x y z)
      (st.expr X >>= fun t => st.expr Y >>= fun v => st.expr Z >>= fun d => internE (.letE t v d))
      a (NodePost st m) := by
  simp only [nodeLetE]
  refine readE_ref hD.exprs hx rfl _ (expr_rd st X).1 (expr_rd st X).2
    (nodeLetE.k_expr_get.none p y z m) fun w _ hw => ?_
  subst hw
  simp only [nodeLetE.k_expr_get]
  refine readE_ref hD.exprs hy rfl _ (expr_rd st Y).1 (expr_rd st Y).2
    (nodeLetE.k_expr_get_2.none p z _ m) fun w' _ hw' => ?_
  subst hw'
  simp only [nodeLetE.k_expr_get_2]
  refine readE_ref hD.exprs hz rfl _ (expr_rd st Z).1 (expr_rd st Z).2
    (nodeLetE.k_expr_get_3.none p _ _ m) fun w'' _ hw'' => ?_
  subst hw''
  simp only [nodeLetE.k_expr_get_3]
  rcases hI : mkLetW m (tblW m EID x) (tblW m EID y) (tblW m EID z) with _ | ⟨r, m₁⟩
  · exact RefE.of_cls0 Err.cls_oob
  obtain ⟨h1, h2, h3⟩ := mkLet_ok m a hA _ _ _ _ _ hI
  rw [liftE_some]
  exact node_leaf h1 h2 h3 (hD.above (mkLetW_above hI)) (mkLetW_mode hI hmode)
    (DK.ofAbove (mkLetW_above hI))

/-- **`node_proj(x, c, z)` refines the twin's `proj` node, both outcomes**: its name read, then
its expression read, as the twin's, then the node interned (`c` the field index `C`). -/
theorem nodeProj_ref (x c z : Word) (X C Z : Nat) (hx : ItemR x X) (hc : ItemR c C) (hz : ItemR z Z) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (nodeProjE p m x c z)
      (st.name X >>= fun t => st.expr Z >>= fun e => internE (.proj t C e)) a (NodePost st m) := by
  simp only [nodeProjE]
  split
  · exact RefE.of_cls0 (by decide)
  rename_i hc0
  rw [itemR_eq hc hc0]
  refine readE_ref hD.names hx rfl _ (name_rd st X).1 (name_rd st X).2
    (nodeProjE.k_name_get.none p c z m) fun w _ hw => ?_
  subst hw
  simp only [nodeProjE.k_name_get]
  refine readE_ref hD.exprs hz rfl _ (expr_rd st Z).1 (expr_rd st Z).2
    (nodeProjE.k_expr_get.none p c _ m) fun w' _ hw' => ?_
  subst hw'
  simp only [nodeProjE.k_expr_get]
  rcases hI : mkProjW m (tblW m NID x) c (tblW m EID z) with _ | ⟨r, m₁⟩
  · exact RefE.of_cls0 Err.cls_oob
  obtain ⟨h1, h2, h3⟩ := mkProj_ok m a hA _ _ _ _ _ hI
  rw [liftE_some]
  exact node_leaf h1 h2 h3 (hD.above (mkProjW_above hI)) (mkProjW_mode hI hmode)
    (DK.ofAbove (mkProjW_above hI))

end claims

/-! ### `ls_put`: the universe list -/

/-- **What `ls_put`'s loop leaves**, from `cnt` items written above `top` (`ls` the twin's handles
of the items left): the twin's arena state unchanged, the result `(top, cnt + |ls|)`, the handles
`ls` above `top + cnt` (inside the top's tier array), the pool below alone, the top after them, and
nothing else changed. -/
structure LsLoopPost (m : Mem) (top cnt : Word) (a : AState) (v : List Word × Mem) (ls : List LIdx)
    (a' : AState) : Prop where
  st : a' = a
  res0 : v.1.headD 0 = top
  cntN : (v.1.tail.headD 0).toNat = cnt.toNat + ls.length
  pcap : pcap v.2 = pcap m
  room : (top &&& 1099511627775).toNat + (v.1.tail.headD 0).toNat ≤
    (m.arr64 (tierA POOL (top >>> 40))).size
  below : ∀ j, j < top.toNat + cnt.toNat → (vpool v.2)[j]? = (vpool m)[j]?
  words : ∀ k (hk : k < ls.length), (vpool v.2)[top.toNat + cnt.toNat + k]? = some ls[k].word.toUInt64
  top' : 0 < (m.arr64 CTL).size → v.2.top = top + v.1.tail.headD 0
  frame : 0 < (m.arr64 CTL).size → PFrame (m.set64 CTL 0 v.2.top) v.2
  dk : DK m v.2

/-- The loop's end: the top after the items written, no item left. -/
theorem lsLoop_done {G : Prop} {st : StateD} (m : Mem) (a : AState) (top cnt : Word) (us : List Nat)
    (hus : ItemsR [] us)
    (hr : (top &&& 1099511627775).toNat + cnt.toNat ≤ (m.arr64 (tierA POOL (top >>> 40))).size) :
    RefE G (.ok ([top, cnt], m.set64 CTL 0 (top + cnt))) (us.mapM st.level) a
      (LsLoopPost m top cnt a) := by
  rcases us with _ | ⟨_, _⟩
  · exact ⟨[], a, rfl, rfl, rfl, by simp, pcap_set64 _ _ _ _, hr,
      fun j _ => by rw [vpool_set64_ne _ _ _ _ (by decide)], fun k hk => by simp at hk,
      fun hc => Mem.top_set64 _ _ hc, fun hc => by rw [Mem.top_set64 _ _ hc]; exact PFrame.refl _,
      DK.set64 _ CTL (by decide) (by decide) _ _⟩
  · exact hus.elim

/-- One item written: the loop's post from the next item on is the post from this one, with the
item's handle `w` first. -/
theorem lsLoopPost_cons {m : Mem} {top cnt w : Word} {a : AState} (ht : top.toNat < 2 ^ 41)
    (hlt : (top &&& 1099511627775).toNat + cnt.toNat < (m.arr64 (tierA POOL (top >>> 40))).size)
    (hs : (m.arr64 (tierA POOL (top >>> 40))).size < 2 ^ 40) (hw : HW w)
    {v : List Word × Mem} {ls : List LIdx} {a' : AState}
    (h : LsLoopPost (m.set64 (tierA POOL (top >>> 40)) ((top &&& 1099511627775) + cnt) w) top
      (cnt + 1) a v ls a') :
    LsLoopPost m top cnt a v (decI w :: ls) a' := by
  have hI := tag_idx_lt top
  have hsp := tag_split top
  have htr := tag_tier_le top ht
  have hIc : ((top &&& 1099511627775) + cnt).toNat = (top &&& 1099511627775).toNat + cnt.toNat := by
    rw [UInt64.toNat_add]; omega
  have htc : (top + cnt).toNat = top.toNat + cnt.toNat := by
    rw [UInt64.toNat_add]; omega
  have hc1 : (cnt + 1).toNat = cnt.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hP : ∀ B : TieredArray, B ≠ ↑POOL ∧ B ≠ POOL1 →
      (m.set64 (tierA POOL (top >>> 40)) ((top &&& 1099511627775) + cnt) w).arr64 B = m.arr64 B :=
    fun B hB => arr64_set64_tier_ne _ _ _ _ _ hB
  have hst : vpool (m.set64 (tierA POOL (top >>> 40)) ((top &&& 1099511627775) + cnt) w) =
      (vpool m).set! (top.toNat + cnt.toNat) w := by
    rw [vpool_stidx m top cnt w ht (by rw [hIc]; exact hlt) (by omega) (by omega), htc]
  have i4 := h.room
  rw [Mem.size_arr64_set64] at i4
  have i3 := h.pcap
  rw [pcap_set64] at i3
  refine ⟨h.st, h.res0, by rw [h.cntN, hc1]; simp; omega, i3, i4, fun j hj => ?_, fun k hk => ?_,
    fun hc => h.top' (by rw [hP CTL (by decide)]; exact hc), fun hc => ?_,
    (DK.tset64 _ _ _ _).trans h.dk⟩
  · rw [h.below j (by rw [hc1]; omega), hst, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    simp [show top.toNat + cnt.toNat ≠ j by omega]
  · cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [h.below _ (by rw [hc1]; omega), hst, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds]
      have : top.toNat + cnt.toNat < 2 ^ 41 := by omega
      simp only [vpool_size, this, ↓reduceIte, Option.some.injEq]
      exact ((word_decI (decI w : LIdx) w hw).mpr rfl).symm
    | succ k =>
      simp only [List.getElem_cons_succ]
      have := h.words k (by simpa using hk)
      rw [hc1] at this
      rw [← this]; congr 1; omega
  · exact PFrame.trans (PFrame.set64_both _ _ _ (PFrame.set64 _ _ _ (PFrame.refl _)) (by decide)
      (by decide)) (h.frame (by rw [hP CTL (by decide)]; exact hc))

section ls
variable (p : Prog) (hE : ExprLookups p) (b : Array UInt8) (hb : b.size < 2 ^ 63) (st : StateD)
  (a : AState)
include hE hb

/-- **`ls_put`'s loop refines the twin's `mapM st.level`, both outcomes**: from position `i`, over
the universe list's items `itemsN b i` (the twin's `us`), an ok run is `LsLoopPost` with the twin's
handles, a reject the first item that is unbound. -/
theorem lsLoopE_ref (top : Word) (ht : top.toNat < 2 ^ 41) (n : Nat) :
    ∀ (m : Mem) (i cnt : Word) (us : List Nat),
    m.arr8 IN = b → TblR m LID st.levels → ItemsR (itemsN b i) us →
    (top &&& 1099511627775).toNat + cnt.toNat ≤ (m.arr64 (tierA POOL (top >>> 40))).size →
    (m.arr64 (tierA POOL (top >>> 40))).size < 2 ^ 40 →
    RefE (closedNV p _root_.L.Checker.nvFns = true)
      (lsPutE.loop1 p n m i top cnt (top >>> 40) (top &&& 1099511627775))
      (us.mapM st.level) a (LsLoopPost m top cnt a) := by
  induction n with
  | zero =>
    intro m i cnt us _ _ _ _ _
    rw [lsPutE.loop1.eq_def]; exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n ih =>
  intro m i cnt us hm hT hus hr hs
  have hb64 : b.size < 2 ^ 64 := by omega
  have hsz : m.len8 IN = UInt64.ofNat b.size := by unfold Mem.len8; rw [hm]
  have hbyte : ((m.arr8 IN)[i.toNat]?.getD 0).toUInt64 = L.Scan.Utf8.byteW b i := by
    rw [hm]; simp [L.Scan.Utf8.byteW, Array.getD_eq_getD_getElem?]
  rw [lsPutE.loop1.eq_def]
  simp only [↓reduceIte, hsz, hbyte]
  split
  · rename_i hle
    rw [itemsN_end b i (UInt64.not_lt.mpr hle)] at hus
    exact lsLoop_done m a top cnt us hus hr
  rename_i hlt
  have hlt' : i < UInt64.ofNat b.size := UInt64.not_le.mp hlt
  split
  · rename_i h93
    rw [itemsN_close b i hlt' h93] at hus
    exact lsLoop_done m a top cnt us hus hr
  rename_i h93
  split
  · rename_i hd
    rcases hc : callW p n "num_end" [i] m with _ | ⟨r, m₁⟩
    · rw [liftE_none, lsPutE.k_num_end.none]; exact RefE.of_cls0 Err.cls_oob
    obtain ⟨s1, hs1, hs1m, hr1⟩ := triple_of_callW (L.Scan.Leaves.numEnd_spec p hE.skip_digits
      hE.num_end b hb64 n ⟨m, Locals.init []⟩ hm i (by
        have := L.Scan.lt_of_lt_ofNat hlt'; omega)) hc
    obtain rfl : m₁ = m := by rw [← hs1, hs1m]
    have he : r.headD 0 = UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat) := by rw [hr1]; rfl
    rw [liftE_some, lsPutE.k_num_end.eq_def]
    dsimp only
    by_cases hne : r.headD 0 ≤ i
    · rw [ite_eq_left hne]
      rw [he] at hne
      rw [itemsN_noprog b i hlt' h93 hd (fun h => absurd hne (UInt64.not_le.mpr h))] at hus
      exact lsLoop_done m₁ a top cnt us hus hr
    rw [ite_eq_right hne, he]
    rw [he] at hne
    have hj : i < UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat) := UInt64.not_le.mp hne
    have hit := itemsN_digit b i hlt' h93 hd hj
    rcases hc2 : callW p n "read_nat" [i, UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)] m₁
      with _ | ⟨r2, m₂⟩
    · rw [liftE_none, lsPutE.k_read_nat.eq_def]; exact RefE.of_cls0 Err.cls_oob
    obtain ⟨s2, hs2, hs2m, hr2⟩ := triple_of_callW (L.Front.Fields.readNat_spec p b hE.read_nat n
      ⟨m₁, Locals.init []⟩ hm i _) hc2
    obtain rfl : m₂ = m₁ := by rw [← hs2, hs2m]
    have hx : r2.headD 0 = L.Front.Fields.rdNatN b i
        (UInt64.ofNat (L.Scan.Leaves.numEndN b i.toNat)) := by
      rw [hr2]; rfl
    rw [liftE_some, lsPutE.k_read_nat.eq_def]
    dsimp only
    by_cases hN : r2.headD 0 = 18446744073709551615
    · rw [ite_eq_left hN]; exact RefE.of_cls0 (by decide)
    rw [ite_eq_right hN, hx]
    rw [hit] at hus
    rcases us with _ | ⟨U, us'⟩
    · exact absurd hus id
    obtain ⟨hU, hus'⟩ := hus
    rw [List.mapM_cons]
    refine readE_ref hT hU rfl _ (level_rd st U).1 (level_rd st U).2
      (lsPutE.k_level_get.none p n top cnt _ _ _ m₂) fun w hok hw => ?_
    by_cases hcap : m₂.len64 (tierA POOL (top >>> 40)) ≤ (top &&& 1099511627775) + cnt
    · rw [lsPutE.k_level_get.abort1 _ _ _ _ _ _ _ _ _ hcap]; exact RefE.of_cls0 rfl
    rw [lsPutE.k_level_get.arm1 _ _ _ _ _ _ _ _ _ hcap]
    have hI := tag_idx_lt top
    have hsp := tag_split top
    have htr := tag_tier_le top ht
    have hlen : (m₂.len64 (tierA POOL (top >>> 40))).toNat =
        (m₂.arr64 (tierA POOL (top >>> 40))).size := by
      simp only [Mem.len64]; exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hIc : ((top &&& 1099511627775) + cnt).toNat =
        (top &&& 1099511627775).toNat + cnt.toNat := by
      rw [UInt64.toNat_add]; omega
    have hlt2 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hcap)
    rw [hlen, hIc] at hlt2
    have hc1 : (cnt + 1).toNat = cnt.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hpt : tierA POOL (top >>> 40) ≠ (CTL : TieredArray) := by simp [tierA, CTL]
    have hf := MemFrame.set64 m₂ (tierA POOL (top >>> 40)) hpt ((top &&& 1099511627775) + cnt) w
    have hR := ih _ _ (cnt + 1) us' (by rw [Mem.arr8_set64_apply]; exact hm)
      (hT.frame hf (.inr (.inl rfl)) (by intro x hx; simp at hx; subst hx; simp [idArrs, tierA])
        (by simp)) hus' (by rw [Mem.size_arr64_set64, hc1]; omega)
      (by rw [Mem.size_arr64_set64]; exact hs)
    have hw32 : HW w := by rw [hw]; exact (hT.read m₂ LID st.levels _ hok).2
    exact RefE.tailMap_pure (k := id) (f := id) (g := fun vs => decI w :: vs) (fun _ => rfl)
      (fun _ => rfl) id (fun _ _ _ hP => lsLoopPost_cons ht hlt2 hs hw32 hP) hR
  · rename_i hd
    rw [itemsN_other b i hlt' h93 hd] at hus
    exact ih m (i + 1) cnt us hm hT hus hr hs

/-- **After `ls_put`**: the twin's arena state unchanged, the slice `(m.top, l)` it returns holds
the twin's handles `ls`, the pool grew, `DECL` and `DLP` unchanged. -/
structure LsPost (m : Mem) (a : AState) (v : List Word × Mem) (ls : List LIdx) (a' : AState) :
    Prop where
  st : a' = a
  res0 : v.1.headD 0 = m.top
  grow : Grows m v.2
  slice : SliceOK v.2 m.top (v.1.tail.headD 0)
  words : sliceL (vpool v.2) m.top.toNat (v.1.tail.headD 0).toNat = lsWords ls
  dk : DK m v.2

/-- **`ls_put(c)` refines the twin's `mapM st.level` over the universe list at `c`, both
outcomes**: its loop's, from the list's first item. -/
theorem lsPut_ref (n : Nat) (m : Mem) (c : Word) (us : List Nat) (hm : m.arr8 IN = b)
    (hT : TblR m LID st.levels) (hpok : PoolOK m) (hus : ItemsR (listN b c) us) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (lsPutE p n m c) (us.mapM st.level) a
      (LsPost m a) := by
  cases n with
  | zero => exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n =>
  simp only [lsPutE]
  split
  · exact RefE.of_cls0 rfl
  rename_i hle
  rw [← top_rdW] at hle
  have hsm := hpok.small
  have h41 := hpok.top41
  have hsz := hsm.tier (m.top >>> 40)
  have hsp := tag_split m.top
  have hlen : (m.len64 (tierA POOL (m.top >>> 40))).toNat =
      (m.arr64 (tierA POOL (m.top >>> 40))).size := by
    simp only [Mem.len64]; exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have ht' : (m.top &&& 1099511627775).toNat ≤ (m.arr64 (tierA POOL (m.top >>> 40))).size := by
    have := UInt64.not_lt.mp hle; rw [UInt64.le_iff_toNat_le, hlen] at this; exact this
  have hL := lsLoopE_ref p hE b hb st a m.top h41 (n + 1) m (c + 1) 0 us hm hT hus
    (by simpa using ht') hsz
  refine RefE.mono hL fun v ls a' hP => ?_
  have F2 := hP.top' hpok.ctl
  have F9 := hP.frame hpok.ctl
  have F1 := hP.cntN
  have F4 := hP.room
  simp only [UInt64.toNat_zero, Nat.zero_add] at F1 F4
  have htc : (m.top + v.1.tail.headD 0).toNat = m.top.toNat + (v.1.tail.headD 0).toNat := by
    rw [UInt64.toNat_add]; omega
  have hg : Grows m v.2 := Grows.intro m v.2 hpok F9
    (fun j hj => hP.below j (by simpa using hj)) (by rw [F2, htc]; omega) (by rw [F2, htc]; omega)
  refine ⟨hP.st, hP.res0, hg, SliceOK.fresh hg F2, ?_, hP.dk⟩
  rw [sliceL, lsWords, List.ext_getElem_iff]
  simp only [F1, List.length_ofFn, List.length_map, true_and]
  intro k hk₁ hk₂
  simp only [List.getElem_ofFn, List.getElem_map]
  have := hP.words k (by simpa using hk₂)
  simp only [UInt64.toNat_zero, Nat.add_zero] at this
  rw [this]; rfl

/-- **`node_const(x, c)` refines the twin's `const` node, both outcomes**: its name read, then its
universe list's (`ls_put`), as the twin's, then the list and the node interned. -/
theorem nodeConst_ref (n : Nat) (m : Mem) (hD : StateDR m st) (hA : ArenaD m a) (hmode : ModeOK m)
    (hm : m.arr8 IN = b) (x c : Word) (X : Nat) (hx : ItemR x X) (us : List Nat)
    (hus : ItemsR (listN b c) us) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (nodeConstE p n m x c)
      (st.name X >>= fun nm => us.mapM st.level >>= fun ls => internLsNode ls >>= fun lsh =>
        internE (.const nm lsh)) a (NodePost st m) := by
  cases n with
  | zero => exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n =>
  simp only [nodeConstE]
  refine readE_ref hD.names hx rfl _ (name_rd st X).1 (name_rd st X).2
    (nodeConstE.k_name_get.none p n c m) fun wn hok hwn => ?_
  subst hwn
  have hwn := (hD.names.read _ _ _ _ hok).2
  simp only [nodeConstE.k_name_get]
  have hL := lsPut_ref p hE b hb st a n m c us hm hD.levels hA.1.lit.1 hus
  rcases h : lsPutE p n m c with e | ⟨r, m₂⟩
  · rw [h] at hL; rw [nodeConstE.k_ls_put.none]; exact RefE.bind_left hL
  rw [h] at hL
  obtain ⟨ls, a₂, hrun, hP⟩ := hL
  obtain rfl := hP.st
  refine RefE.bind_right hrun ?_
  simp only [nodeConstE.k_ls_put]
  have hg := hP.grow
  have hA₂ := L.Arena.ArenaD.grow m m₂ hg a₂ hA
  have hmo₂ := L.Arena.ModeOK.grows hmode hg
  have hq := hP.slice
  rw [← hP.res0] at hq
  rcases h2 : callW p n "intern_ls" [r.headD 0, r.tail.headD 0] m₂ with _ | ⟨r2, m₃⟩
  · rw [liftE_none, nodeConstE.k_intern_ls.none]; exact RefE.of_cls0 Err.cls_oob
  rw [liftE_some]
  obtain ⟨s2, rfl, -, hI2⟩ := triple_of_callW (internLs_spec p hE.front.lit_hash hE.front.limbs_eq
    hE.ls_match hE.ls_find hE.ls_push hE.intern_ls n ⟨m₂, Locals.init []⟩ _ _
    (show pcap m₂ < 2 ^ 64 by have := hA₂.1.lit.1.cap; omega)
    (show (r.headD 0).toNat + (r.tail.headD 0).toNat ≤ pcap m₂ by
      have := hA₂.1.lit.1.top; simp only [SliceOK] at hq; omega)) h2
  simp only [nodeConstE.k_intern_ls]
  split
  · exact RefE.of_cls0 rfl
  rename_i hg32
  have hg32' : (r2.headD 0).toNat < 2 ^ 32 := by simpa [UInt64.lt_iff_toNat_lt] using hg32
  rcases hI : ceinternW s2.mem (tblW m NID x) (r2.headD 0) with _ | ⟨w, m₁⟩
  · exact RefE.of_cls0 Err.cls_oob
  have hk : sliceL (vpool m₂) (r.headD 0).toNat (r.tail.headD 0).toNat = lsWords ls := by
    rw [hP.res0]; exact hP.words
  obtain ⟨l1, l2, l3, lf⟩ := internLs_D m₂ a₂ hA₂ (r2.headD 0) s2.mem (r.headD 0) _ hq _ hk
    (ModeOK.slice0 hmo₂ hq) hI2
  obtain ⟨c1, c2, c3, cf⟩ := internConst_D s2.mem _ l2 w m₁ (tblW m NID x) (r2.headD 0) hwn hg32' hI
  have hab : Above64 m m₂ := MemFrame.above (grows_frame _ _ hg) (by simp [POOL, POOL1])
  refine RefE.bind_right (AM.run_of_ok _ a₂ l1) ?_
  rw [l3]
  exact node_leaf c1 c2 c3 (((hD.above hab).above (MemFrame.above lf
      (by simp [tier1, lsSch, LSREC, LSSLOT, LSHP]))).above
      (MemFrame.above cf (by simp [tier1, constSch, CREC, CSLOT, CLP])))
    (MemFrame.modeOK cf (by decide) (by decide) (MemFrame.modeOK lf (by decide) (by decide) hmo₂))
    ((hP.dk.trans (DK.ofFrame lf)).trans (DK.ofFrame cf))

end ls

/-! ### The literals (outside the verdict closure: their `Option` models) -/

section lits
variable {G : Prop} (b : ByteArray) (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63)
  {m m₁ : Mem} {a : AState} {st : StateD} (hA : ArenaD m a) (hD : StateDR m st) (hmode : ModeOK m)
  {w : Word}
include h64 hsize hA hD hmode

theorem lit_leaf (c d : Word) (n : Nat) (hv : NatValR b c d n) (hI : litW b.data m c d = some (w, m₁)) :
    RefE G (.ok (w, m₁)) (internE (.lit (.natVal n))) a (NodePost st m) := by
  unfold litW at hI
  obtain ⟨hcd, -, hdig, hn⟩ := natValR_decN b h64 hsize c d n hv
  cases hN : natDecW b.data m c d with
  | none => rw [hN, litW.k_nat_dec.none] at hI; cases hI
  | some q =>
  obtain ⟨r, m₂⟩ := q
  obtain ⟨l, rfl, hg, hsl, hnm, hpv⟩ :=
    natDecW_val b.data m m₂ c d r hA.1.lit.1 (UInt64.le_of_lt hcd) hdig hN
  rw [hN] at hI
  replace hI := litK_intern hI
  simp only [List.headD_cons, List.tail_cons] at hI
  have hA' := L.Arena.ArenaD.grow m m₂ hg a hA
  have hmo₂ := L.Arena.ModeOK.grows hmode hg
  obtain ⟨h1, h2, h3, hf⟩ := internLit_D m₂ a hA' w m₁ m.top l hsl hnm (ModeOK.slice0 hmo₂ hsl) hI
  rw [hpv, ← hn] at h1 h2 h3
  exact node_leaf h1 h2 h3 ((hD.frame (grows_frame _ _ hg) (by tapart) (by tapart)).above
    (MemFrame.above hf (by simp [tier1, litSch, REC, SLOT])))
    (MemFrame.modeOK hf (by decide) (by decide) hmo₂) ((natDecW_dk hN).trans (DK.ofFrame hf))

theorem litStr_leaf (c d : Word) (s : String) (hv : StrR b c d s)
    (hI : litStrW b.data m c d = some (w, m₁)) :
    RefE G (.ok (w, m₁)) (internE (.lit (.strVal s))) a (NodePost st m) := by
  unfold litStrW at hI
  split at hI
  · cases hI
  cases hP : strPutEscW b.data m c d with
  | none => rw [hP, litStrW.k_str_put_esc.none] at hI; cases hI
  | some q =>
  obtain ⟨l, m₂⟩ := q
  obtain ⟨hg, hsl, hk⟩ :=
    ConAgua.Front.UnescapeLink.strPutEsc_link h64 b hsize m m₂ hA.1.lit.1 c d s hv l hP
  rw [hP] at hI
  simp only [litStrW.k_str_put_esc] at hI
  split at hI
  · cases hI
  split at hI
  · cases hI
  have hA' := L.Arena.ArenaD.grow m m₂ hg a hA
  have hmo₂ := L.Arena.ModeOK.grows hmode hg
  obtain ⟨h1, h2, h3, hf⟩ := internLitStr_D m₂ a hA' w m₁ m.top l hsl s hk (ModeOK.slice0 hmo₂ hsl) hI
  exact node_leaf h1 h2 h3 ((hD.frame (grows_frame _ _ hg) (by tapart) (by tapart)).above
    (MemFrame.above hf (by simp [tier1, litSch, REC, SLOT])))
    (MemFrame.modeOK hf (by decide) (by decide) hmo₂) ((strPutEscW_dk hP).trans (DK.ofFrame hf))

theorem litBytes_leaf (c d : Word) (bs : ByteArray) (hv : HexR b c d bs)
    (hI : litBytesW b.data m c d = some (w, m₁)) :
    RefE G (.ok (w, m₁)) (internE (.lit (.byteArrayVal bs))) a (NodePost st m) := by
  unfold litBytesW at hI
  split at hI
  · cases hI
  obtain ⟨v, e, hvy, hez, hq⟩ := hv
  unfold scanQuotedHex at hq
  split at hq
  · cases hq
  rename_i s e' hs
  split at hq
  · rename_i bs' hhex
    obtain ⟨hbb, he⟩ := ScanRes.ok.inj hq
    rw [hbb] at hhex
    rw [← he] at hez
    have hS : StrR b c d s := ⟨v, e', hvy, hez, hs⟩
    cases hP : strPutEscW b.data m c d with
    | none => rw [hP] at hI; simp [litBytesW.k_str_put_esc] at hI
    | some q =>
    obtain ⟨l, m₂⟩ := q
    obtain ⟨hg, hsl, hk⟩ :=
      ConAgua.Front.UnescapeLink.strPutEsc_link h64 b hsize m m₂ hA.1.lit.1 c d s hS l hP
    rw [hP] at hI
    simp only [litBytesW.k_str_put_esc] at hI
    split at hI
    · cases hI
    split at hI
    · cases hI
    obtain ⟨hg₃, hsl₃, hk₃⟩ := hexPack_link m m₂ hA.1.lit.1 hg l hsl s.toUTF8 bs
      (by rw [hk, strWords_eq_bytesWords]) _
      (by simp [ByteArray.emptyWithCapacity, ByteArray.size]; rfl) hhex
    have hA' := L.Arena.ArenaD.grow m _ hg₃ a hA
    have hmo₃ := L.Arena.ModeOK.grows hmode hg₃
    obtain ⟨h1, h2, h3, hf⟩ := internLitBytes_D _ a hA' w m₁ m.top _ hsl₃ bs hk₃
      (ModeOK.slice0 hmo₃ hsl₃) hI
    exact node_leaf h1 h2 h3 ((hD.frame (grows_frame _ _ hg₃) (by tapart) (by tapart)).above
      (MemFrame.above hf (by simp [tier1, litSch, REC, SLOT])))
      (MemFrame.modeOK hf (by decide) (by decide) hmo₃)
      ((strPutEscW_dk hP).trans (((packW_dk _ _ _ _).trans
        (DK.set64 _ CTL (by decide) (by decide) _ _)).trans (DK.ofFrame hf)))
  · cases hq

end lits

section node
variable (p : Prog) (hE : ExprLookups p) (hS : ScanLookups p) (bb : ByteArray)
  (h64 : System.Platform.numBits = 64) (hb : bb.size < 2 ^ 63) (st : StateD) (a : AState)
include hE hS h64 hb

/-- **`expr_node(pl, a, c, d)` refines the twin's node (`exprOp`), both outcomes**: on fields `f`
that con-leche's scanner relates to the expression record `r` (`ExprR`), an ok run interns the
twin's node (`NodePost`), a reject is the twin's node failing at its first read that misses. -/
theorem exprNode_ref (n : Nat) (m : Mem) (hD : StateDR m st) (hA : ArenaD m a) (hmode : ModeOK m)
    (hm : m.arr8 IN = bb.data) (f : Fld) (r : ExprRec) (hR : ExprR bb r f) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (exprNodeE p n m f.pl f.a f.c f.d)
      (exprOp st r) a (NodePost st m) := by
  cases n with
  | zero => exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n =>
  simp only [exprNodeE]
  have hb' : bb.data.size < 2 ^ 63 := hb
  have hpre : m.arr8 IN = bb.data ∧ pcap m < 2 ^ 63 ∧ m.top.toNat ≤ pcap m :=
    ⟨hm, hA.1.lit.1.cap, hA.1.lit.1.top⟩
  cases r with
  | bvar k =>
    obtain ⟨hp, hx⟩ := hR
    simp only [hp, ↓reduceIte]
    split
    · exact RefE.of_cls0 (by decide)
    rename_i hn
    rcases hI : binternW m f.a with _ | ⟨w, m₁⟩
    · exact RefE.of_cls0 Err.cls_oob
    obtain ⟨h1, h2, h3, hf⟩ := internBVar_DF m a hA w m₁ f.a hI
    rw [show exprOp st (.bvar k) = internE (.bvar f.a.toNat) by rw [itemR_eq hx hn]; rfl]
    exact node_leaf h1 h2 h3 (hD.above (MemFrame.above hf (by simp [tier1, bvarSch, BREC, BSLOT])))
      (MemFrame.modeOK hf (by decide) (by decide) hmode) (DK.ofFrame hf)
  | sort u =>
    obtain ⟨hp, hx⟩ := hR
    simp only [hp, ↓reduceIte]
    show RefE _ _ (st.level u >>= fun l => internE (.sort l)) _ _
    refine readE_ref hD.levels hx rfl _ (level_rd st u).1 (level_rd st u).2
      (exprNodeE.k_level_get.none p m) fun w hok hw => ?_
    subst hw
    simp only [exprNodeE.k_level_get]
    rcases hI : sointernW m (tblW m LID f.a) with _ | ⟨w, m₁⟩
    · exact RefE.of_cls0 Err.cls_oob
    obtain ⟨h1, h2, h3, hf⟩ := internSort_D m a hA w m₁ _ (hD.levels.read _ _ _ _ hok).2 hI
    exact node_leaf h1 h2 h3
      (hD.above (MemFrame.above hf (by simp [tier1, sortSch, SOREC, SOSLOT, SOLP])))
      (MemFrame.modeOK hf (by decide) (by decide) hmode) (DK.ofFrame hf)
  | app fn x =>
    obtain ⟨hp, hx, hy⟩ := hR
    simp only [hp, ↓reduceIte, true_or]
    have h := nodeBin_ref p hD a hA hmode 10 _ _ _ _ hx hy
    simp only [binV, ↓reduceIte] at h
    exact h
  | lam nm bi ty bd =>
    obtain ⟨hp, hx, hy⟩ := hR
    simp only [hp, ↓reduceIte, true_or, or_true]
    have h := nodeBin_ref p hD a hA hmode 11 _ _ _ _ hx hy
    simp only [binV, show (11 : Word) ≠ 10 by decide, ↓reduceIte] at h
    exact h
  | forallE nm bi ty bd =>
    obtain ⟨hp, hx, hy⟩ := hR
    simp only [hp, ↓reduceIte, or_true]
    have h := nodeBin_ref p hD a hA hmode 12 _ _ _ _ hx hy
    simp only [binV, show (12 : Word) ≠ 10 by decide, show (12 : Word) ≠ 11 by decide,
      ↓reduceIte] at h
    exact h
  | letE nm ty vl bd nd =>
    obtain ⟨hp, hx, hy, hz⟩ := hR
    simp only [hp, ↓reduceIte]
    exact nodeLet_ref p hD a hA hmode _ _ _ _ _ _ hx hy hz
  | proj tn ix s =>
    obtain ⟨hp, hx, hy, hz⟩ := hR
    simp only [hp, ↓reduceIte]
    exact nodeProj_ref p hD a hA hmode _ _ _ _ _ _ hx hy hz
  | const nm us =>
    obtain ⟨hp, hx, hus⟩ := hR
    simp only [hp, ↓reduceIte]
    exact nodeConst_ref p hE bb.data hb' st a n m hD hA hmode hm _ _ _ hx us hus
  | natVal k =>
    rcases hR with ⟨hp, -, hv⟩ | hp
    · simp only [hp, ↓reduceIte]
      rcases hI : callW p n "node_lit" [f.c, f.d] m with _ | ⟨r, m₁⟩
      · exact RefE.of_cls0 Err.cls_oob
      obtain ⟨s1, rfl, -, hW⟩ := triple_of_callW
        (nodeLit_spec p hE bb.data n ⟨m, Locals.init []⟩ f.c f.d hpre) hI
      simp only [liftE_some, exprNodeE.k_node_lit]
      exact lit_leaf bb h64 hb hA hD hmode _ _ k hv hW
    · simp only [hp]; exact RefE.of_cls0 rfl
  | strVal s =>
    obtain ⟨hp, hv⟩ := hR
    simp only [hp, ↓reduceIte]
    rcases hI : callW p n "node_lit_str" [f.c, f.d] m with _ | ⟨r, m₁⟩
    · exact RefE.of_cls0 Err.cls_oob
    obtain ⟨s1, rfl, -, hW⟩ := triple_of_callW (nodeLitStr_spec p hE bb.data (hS.get "byte_in")
      (hS.get "hex_val") (hS.get "hex4") (hS.get "esc_sur") (hS.get "esc_one") (hS.get "utf8_put")
      (hS.get "str_put_esc") n ⟨m, Locals.init []⟩ f.c f.d hpre) hI
    simp only [liftE_some, exprNodeE.k_node_lit]
    exact litStr_leaf bb h64 hb hA hD hmode _ _ s hv hW
  | byteArrayVal s =>
    obtain ⟨hp, hv⟩ := hR
    simp only [hp, ↓reduceIte]
    rcases hI : callW p n "node_lit_bytes" [f.c, f.d] m with _ | ⟨r, m₁⟩
    · exact RefE.of_cls0 Err.cls_oob
    obtain ⟨s1, rfl, -, hW⟩ := triple_of_callW (nodeLitBytes_spec p hE bb.data (hS.get "byte_in")
      (hS.get "hex_val") (hS.get "hex4") (hS.get "esc_sur") (hS.get "esc_one") (hS.get "utf8_put")
      (hS.get "str_put_esc") n ⟨m, Locals.init []⟩ f.c f.d hpre) hI
    simp only [liftE_some, exprNodeE.k_node_lit]
    exact litBytes_leaf bb h64 hb hA hD hmode _ _ s hv hW

/-- **`apply_expr(pl, idx, a, c, d)` refines `parseExprEntryD st i r`, both outcomes**: on fields
`f` that con-leche's scanner relates to the expression record `r` and an index word read for `i`, an
ok run is the twin's entry with `ArenaD`, `StateDR` and the mode after (`EntryPost`), a reject is
its index test failing, then its node's first read that misses. -/
@[refines ConRon.Arena.Frontend.parseExprEntryD]
theorem applyExpr_ref (n : Nat) (m : Mem) (hD : StateDR m st) (hA : ArenaD m a) (hmode : ModeOK m)
    (hm : m.arr8 IN = bb.data) (f : Fld) (i : Nat) (r : ExprRec) (hI : ItemR f.idx i)
    (hR : ExprR bb r f) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyExprE p n m f.pl f.idx f.a f.c f.d)
      (parseExprEntryD st i r) a (EntryPost m) := by
  cases n with
  | zero => exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n =>
  simp only [applyExprE]
  rw [parseExprEntryD_eq]
  refine freshE_ref hD.exprs hI rfl _ (expr_fr st i).1 (expr_fr st i).2
    (applyExprE.k_expr_fresh.none p n f.pl f.idx f.a f.c f.d m) fun w _ hi => ?_
  subst hi
  simp only [applyExprE.k_expr_fresh]
  have hN := exprNode_ref p hE hS bb h64 hb st a n m hD hA hmode hm f r hR
  rcases h : exprNodeE p n m f.pl f.a f.c f.d with e | ⟨h', m₁⟩
  · rw [h] at hN; rw [applyExprE.k_expr_node.none]; exact RefE.bind_left hN
  rw [h] at hN
  obtain ⟨y, a₁, hrun, hP⟩ := hN
  refine RefE.bind_right hrun ?_
  simp only [applyExprE.k_expr_node]
  split
  · exact RefE.of_cls0 rfl
  rename_i hw
  rcases hp : tblPutW m₁ EID f.idx h' with _ | m₂
  · rw [liftE_none, applyExprE.k_expr_put.none]; exact RefE.of_cls0 Err.cls_oob
  rw [liftE_some]
  simp only [applyExprE.k_expr_put]
  have hfp := tblPutW_frame (.inr (.inr rfl)) hp
  refine ⟨_, a₁, rfl, ⟨ArenaD.putT _ _ _ hP.arena EID (.inr (.inr rfl)) _ _ hp, ?_,
    MemFrame.modeOK hfp (h := hP.mode), hP.dk.trans (DK.ofFrame hfp (by decide) (by decide))⟩⟩
  rw [hP.res]
  exact hP.state.putExpr (MemFrame.refl [] [] m₁) (by simp) (by simp) (by simp) f.idx h' hp
    (by simpa [UInt64.lt_iff_toNat_lt] using hw) _ (fun j => IdTable.get?_insert _ _ _ _) rfl rfl

end node

end L.Front
