module

public import ConAgua.Arena.DeclBasisNames
public import ConAgua.Arena.LitProjSpec
public import ConAgua.Arena.DeclStep
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Arena.DeclAndPinIndCopy2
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

#print declStoresStringW
#check @declStoresStringW.arm1
#check @declStoresStringW.k_pin_at.arm1
#check @declStoresStringW.k_pin_at.arm2
#check @declStoresStringW.k_pin_at.arm3
#check @declStoresStringW.k_pin_at.eq_1

end L.Ind
