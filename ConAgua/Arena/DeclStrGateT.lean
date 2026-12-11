module

public import ConAgua.Arena.DeclBasisNames
public import ConAgua.Arena.LitProjSpec
public import ConAgua.Arena.DeclStep
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Arena.DeclAndPinIndCopy2
import ConAgua.Checker.NoVerdictTree
import all ConAgua.Arena.DeclStep

@[expose] public section

/-!
# The two `String` gates around a declaration (lane `ronsync17`, helper `ronsync17-str`)

`block_has_name`, `decl_stores_string`, `str_gate_ok`, `str_gate_before`, `str_gate_after`
(`DeclStep.lean`; twins con-ron's `blockHasName`, `declStoresString`, `strGateOk` in `Core.lean`,
`strGateBefore`, `strGateAfter` in `CheckDecl.lean`). The declaration's words are `basis_names_ok`'s
(`BnoArgs`: the front's kind word, a one-constant record's name word, an inductive block's `EREC`
slice), so `check_decl` hands both the same facts.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena
open L.Front (DECL)

/-! ## `block_has_name` -/

/-- **The model of `block_has_name(o, l, n)`**. -/
l_model blockHasName_specW (p : Prog) (hp : p.lookup "block_has_name" = some blockHasNameL)
  fns [hp ↦ blockHasNameW list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specT, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]

/-- **`block_has_name(o, l, n)` is the twin's `blockHasName block (decI n)`** for a block at the
`EREC` slice `(o, l)` (`BlockAt`), a read. -/
theorem bhnW_ok {nw : Word} (hn : H nw) :
    ∀ (k : Nat) (m : Mem) (bo bl : Word) (block : List IConstantInfo) (r : List Word) (m' : Mem),
    BlockAt bo bl block m → blockHasNameW k m bo bl nw = some (r, m') →
    m' = m ∧ r = [if blockHasName block (decI nw) then 1 else 0] := by
  intro k
  induction k with
  | zero => intro m bo bl block r m' _ h; simp [blockHasNameW.eq_1] at h
  | succ k ih =>
  intro m bo bl block r m' ⟨hd, hb⟩ h
  by_cases h0 : bl = 0
  · rw [blockHasNameW.arm1 k m bo bl nw h0] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst h0
    simp only [L.Front.decCIsR, UInt64.toNat_zero, List.range_zero, List.mapM_nil, Option.pure_def,
      Option.some.injEq] at hd
    subst hd
    simp [blockHasName]
  rw [blockHasNameW.eq_2, ite_eq_right h0] at h
  have hbl0 : bl.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp (by simpa using e))
  obtain ⟨l, hl⟩ : ∃ l, bl.toNat = l + 1 := ⟨bl.toNat - 1, by omega⟩
  rw [hl, decCIsR_succ] at hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hd
  obtain ⟨c, ⟨v, hv, hc⟩, cs, hcs, rfl⟩ := hd
  obtain ⟨w, hw, rfl⟩ : ∃ w, erecP m bo.toNat = some w ∧ w.toNat = v := by
    simp only [nat?, Option.map_eq_some_iff] at hv; exact hv
  have hcv := decCI_cv hc
  obtain ⟨wn, hwn, hwnl, hname⟩ := decCV_name hcv
  have hq1 : (w + (CI.cv + CV.name)).toNat = w.toNat + CI.cv.toNat :=
    off_add_toNat CI.cv_name_toNat (erecP_lt64 hwn)
  have e1 : rdW (m.arr64 (tierA EREC (bo >>> 40))) (bo &&& 1099511627775) = w := by
    rw [erRd_congr (m := m) (m' := m) rfl rfl]; exact erRd_of _ _ hw
  have e2 : rdW (m.arr64 (tierA EREC ((w + (CI.cv + CV.name)) >>> 40)))
      ((w + (CI.cv + CV.name)) &&& 1099511627775) = wn := by
    rw [erRd_congr (m := m) (m' := m) rfl rfl]; exact erRd_of _ _ (by rw [hq1]; exact hwn)
  rw [e1, e2] at h
  have hcn : c.name = decI wn := by
    rw [← hname]; cases c <;> rfl
  by_cases he : wn = nw
  · rw [ite_eq_left he] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst he
    simp [blockHasName, hcn]
  rw [ite_eq_right he] at h
  have hne : (c.name == decI nw) = false := by
    rw [hcn, decI_beq _ _ hwnl hn]; simp [he]
  rcases h2 : blockHasNameW k m (bo + 1) (bl - 1) nw with _ | ⟨r2, m2⟩
  · rw [h2, blockHasNameW.k_block_has_name.eq_1] at h; cases h
  rw [h2, blockHasNameW.k_block_has_name.arm1] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hb1 : (bo + 1).toNat = bo.toNat + 1 := L.toNat_add_ofNat_of_lt bo 1 (by omega)
  have hl1 : (bl - 1).toNat = l := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
  obtain ⟨rfl, hr⟩ := ih m (bo + 1) (bl - 1) cs r2 m2 ⟨by rw [hb1, hl1]; exact hcs,
    by rw [hb1, hl1]; omega⟩ h2
  refine ⟨rfl, ?_⟩
  simp only [blockHasName, hne, Bool.false_eq_true, ite_false, hr, List.headD_cons]

/-! ## `decl_stores_string` -/

/-- **The model of `decl_stores_string(i, bo, bl)`**. -/
l_model declStoresString_specW (p : Prog)
    (hp : p.lookup "decl_stores_string" = some declStoresStringL)
  fns [hp ↦ declStoresStringW list]
  specs [callW_spec p n "pin_at", callW_spec p n "block_has_name"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]

section gate
variable {p : Prog}

/-- One-constant declarations' answer: the name word against `String`'s. -/
theorem dss_one {nw sw : Word} {cv : IConstantVal} (hw : NameW nw cv) (hs : H sw) :
    [if nw = sw then (1 : Word) else 0] = [if (cv.name == (decI sw : NIdx)) then 1 else 0] := by
  rw [← hw.2, decI_beq _ _ hw.1 hs]
  by_cases h : nw = sw <;> simp [h]

/-- **`decl_stores_string(i, bo, bl)` refines `declStoresString d`**, a read, for the
declaration's words (`BnoArgs`, `basis_names_ok`'s): the pinned `String` (`pin_at(5)`), then an
inductive block's names (`bhnW_ok`), a quotient record's `false`, a one-constant record's name. -/
@[refines ConRon.Arena.declStoresString]
theorem dss_sim (hp : p.lookup "decl_stores_string" = some declStoresStringL)
    (hpa : p.lookup "pin_at" = some pinAtL) (hbh : p.lookup "block_has_name" = some blockHasNameL)
    {n : Nat} {m : Mem} {a : AState} {d : IDeclaration} {i bo bl : Word} (hP : PinsR m a.pins)
    (hA : BnoArgs d (rdW (m.arr64 DECL) (1 + 8 * i)) (rdW (m.arr64 DECL) (2 + 8 * i) &&& 4294967295)
      bo bl m) :
    Sim (callW p n "decl_stores_string" [i, bo, bl] m) (declStoresString d) a
      (fun r b m' a' => m' = m ∧ a' = a ∧ r = [if b then 1 else 0]) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (declStoresString_specW p hp n _ i bo bl) h
  generalize s'.mem = m' at hW ⊢
  cases n with
  | zero => simp [declStoresStringW] at hW
  | succ n =>
  rw [declStoresStringW.arm1] at hW
  rcases c1 : callW p n "pin_at" [5] m with _ | ⟨r1, m1⟩
  · rw [c1, declStoresStringW.k_pin_at.eq_1] at hW; cases hW
  rw [c1] at hW
  obtain ⟨s1, hs1, hm1, -, hl1, hrun1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hpa n _ a hP 5) c1
  have e1 : m1 = m := by rw [← hs1, hm1]
  subst e1
  have hps : pinString.run a = .ok (decI (r1.headD 0), a) := hrun1
  have run : ∀ b, (match d with
      | .indDecl block _ => (pure (blockHasName block (decI (r1.headD 0))) : AM Bool)
      | .quotDecl _ _ => pure false
      | .axiomDecl cv => pure (cv.name == decI (r1.headD 0))
      | .defnDecl cv _ _ => pure (cv.name == decI (r1.headD 0))
      | .thmDecl cv _ => pure (cv.name == decI (r1.headD 0))
      | .opaqueDecl cv _ => pure (cv.name == decI (r1.headD 0))).run a = .ok (b, a) →
      (declStoresString d).run a = .ok (b, a) := by
    intro b hb
    unfold declStoresString
    rw [StateT.run_bind, hps]
    exact hb
  cases d with
  | indDecl block nP =>
    obtain ⟨hk, hB⟩ := hA
    rw [declStoresStringW.k_pin_at.arm1 _ _ _ _ _ _ _ hk] at hW
    rcases c2 : callW p n "block_has_name" [bo, bl, r1.headD 0] m1 with _ | ⟨r2, m2⟩
    · rw [c2] at hW; simp [declStoresStringW.k_block_has_name] at hW
    rw [c2] at hW
    obtain ⟨s2, rfl, -, hW2⟩ := triple_of_callW (s₀ := ⟨m1, Locals.init []⟩)
      (blockHasName_specW p hbh n _ bo bl (r1.headD 0)) c2
    obtain ⟨hm2, hr2⟩ := bhnW_ok hl1 n m1 bo bl block _ _ hB hW2
    simp only [declStoresStringW.k_block_has_name, hm2, hr2, Option.some.injEq,
      Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨_, a, run _ rfl, rfl, rfl, by simp⟩
  | quotDecl k cv =>
    rw [declStoresStringW.k_pin_at.arm2 _ _ _ _ _ _ _ (by rw [hA]; decide) hA] at hW
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hW)
    exact ⟨false, a, run _ rfl, rfl, rfl, rfl⟩
  | axiomDecl cv =>
    obtain ⟨hk, hw⟩ := hA
    rw [declStoresStringW.k_pin_at.arm3 _ _ _ _ _ _ _ (by rw [hk]; decide) (by rw [hk]; decide)]
      at hW
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hW)
    exact ⟨_, a, run _ rfl, rfl, rfl, dss_one hw hl1⟩
  | defnDecl cv v hh =>
    obtain ⟨hk, hw⟩ := hA
    rw [declStoresStringW.k_pin_at.arm3 _ _ _ _ _ _ _ (by rw [hk]; decide) (by rw [hk]; decide)]
      at hW
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hW)
    exact ⟨_, a, run _ rfl, rfl, rfl, dss_one hw hl1⟩
  | thmDecl cv v =>
    obtain ⟨hk, hw⟩ := hA
    rw [declStoresStringW.k_pin_at.arm3 _ _ _ _ _ _ _ (by rw [hk]; decide) (by rw [hk]; decide)]
      at hW
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hW)
    exact ⟨_, a, run _ rfl, rfl, rfl, dss_one hw hl1⟩
  | opaqueDecl cv v =>
    obtain ⟨hk, hw⟩ := hA
    rw [declStoresStringW.k_pin_at.arm3 _ _ _ _ _ _ _ (by rw [hk]; decide) (by rw [hk]; decide)]
      at hW
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hW)
    exact ⟨_, a, run _ rfl, rfl, rfl, dss_one hw hl1⟩

end gate

/-! ## The gates -/

/-- **The model of `str_gate_ok(vis)`**. -/
l_model strGateOk_specW (p : Prog) (hp : p.lookup "str_gate_ok" = some strGateOkL)
  fns [hp ↦ strGateOkW list]
  specs [callW_spec p n "str_table_ok"]
  grind [arena_grind] extra [ld64_rdW_specE]

/-- **The model of `str_gate_after`, both outcomes**: the reads lifted. -/
l_model strGateAfter_specE (p : Prog) (hp : p.lookup "str_gate_after" = some strGateAfterL)
  fns [hp ↦ strGateAfterE]
  specs [callW_spec p n "decl_stores_string", callW_spec p n "str_gate_ok"]
  grind [arena_grind] extra [ld64_rdW_specE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `str_gate_before`, both outcomes**: the reads lifted, the certificates' gate
through its run. -/
l_model strGateBefore_specE (p : Prog) (hp : p.lookup "str_gate_before" = some strGateBeforeL)
  fns [hp ↦ strGateBeforeE]
  specs [callW_spec p n "decl_stores_string", callW_spec p n "rom_pin_sets"]
  grind [arena_grind] extra [ld64_rdW_specE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

#print strGateOkW.k_str_table_ok
#print strGateAfterE.k_decl_stores_string
#print strGateAfterE.k_str_gate_ok
#print strGateAfterE.j1
#print strGateBeforeE.k_decl_stores_string
#print strGateBeforeE.k_rom_pin_sets
#print strGateBeforeE.j1
#print strGateBeforeE.k_check_str_cert_pin

end L.Ind
