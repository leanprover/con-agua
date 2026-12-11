module

public import ConAgua.Arena.LitProjSpec
public import ConAgua.Arena.StrLitCtor
import ConAgua.L.ModelGen
import all ConAgua.Arena.LitProj
import ConAgua.Arena.DefEqLeaves2

@[expose] public section

/-!
# `byte_lit_data` refines `byteLitData` (lane `ronsync17`, helper `ronsync17-core`)

The model of `str_lit_ctor`'s proof (`StrLitCtor.lean`): the literal-independent prefix, the
literal's record at the memory after it (the twin's store still views the handle: `VMono`), the
spine of its bytes (`byte_lit_cons_spine`, by induction on the bytes), `Array.mk`.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

l_model constEZero_specC (p : Prog) (hp : p.lookup "const_e_zero" = some constEZeroL)
  fns [hp ↦ cezW list]
  specs [callW_spec p n "pin_word", callW_spec p n "str_ls1", callW_spec p n "intern_const"]
  grind [arena_grind] finish [L.Ind.ntBW] gen 30 bind L.Ind.ntBW pfuel

l_model byteLitConsSpine_spec (p : Prog) (hp : p.lookup "byte_lit_cons_spine" = some byteLitConsSpineL)
  fns [hp ↦ bspineW]
  specs [callW_spec p n "byte_lit_cons_spine", callW_spec p n "rom_lit", callW_spec p n "mk_app"]
  grind [arena_grind] finish [L.Ind.ntBW] gen 20 bind L.Ind.ntBW pfuel

l_model byteLitData_spec (p : Prog) (hp : p.lookup "byte_lit_data" = some byteLitDataL)
  fns [hp ↦ bdataW]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "const_e_zero",
    callW_spec p n "mk_app", callW_spec p n "byte_lit_cons_spine"]
  grind [arena_grind] fold [tierW, idxW]
  extra [evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  finish [L.Ind.ntBW, tierW, idxW] gen 30 bind L.Ind.ntBW pfuel

/-- What `byte_lit_data`'s refinement needs of a program. -/
structure ByteDataProg (p : Prog) : Prop where
  str : StrLitProg p
  cez : p.lookup "const_e_zero" = some constEZeroL
  spine : p.lookup "byte_lit_cons_spine" = some byteLitConsSpineL
  data : p.lookup "byte_lit_data" = some byteLitDataL

/-- `byte_lit_data(h)` refines `byteLitData b` at a byte array literal `h`. -/
def ByteLitDataOK (p : Prog) : Prop :=
  ∀ (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (M : ModeMaps) (eb h : Word) (b : ByteArray), CoreS dn s₀.mem a₀ vis fe M eb → HW h →
    a₀.store.view (decE h) = some (.lit (.byteArrayVal b)) →
    CoreSpec p n "byte_lit_data" [h] (byteLitData b) decH s₀ a₀ dn vis fe M eb

/-! ## The twin, in the L code's pieces -/

/-- The literal-independent prefix of `byteLitData`: `(UInt8, cons, ofNat, nil)`. -/
def bytePreT : AM (EIdx × EIdx × EIdx × EIdx) := do
  let un ← pinUInt8
  let uc ← constE un
  let ln ← pinListNil
  let lnc ← constEZero ln
  let nilE ← internE (.app lnc uc)
  let lcn ← pinListCons
  let lcc ← constEZero lcn
  let cons ← internE (.app lcc uc)
  let on ← pinUInt8OfNat
  let ofNat ← constE on
  pure (uc, cons, ofNat, nilE)

/-- The rest of `byteLitData`. -/
def byteRestT (uc cons ofNat nilE : EIdx) (b : ByteArray) : AM EIdx := do
  let spine ← byteLitConsSpine cons ofNat nilE b.data.toList
  let amn ← pinArrayMk
  let amc ← constEZero amn
  let am ← internE (.app amc uc)
  internE (.app am spine)

theorem byteLitData_eq (b : ByteArray) :
    byteLitData b = bytePreT >>= fun t => byteRestT t.1 t.2.1 t.2.2.1 t.2.2.2 b := by
  simp only [byteLitData, bytePreT, byteRestT, bind_assoc, pure_bind]

theorem vmono_constEZero (n : NIdx) : VMono (constEZero n) := by
  unfold constEZero zeroLevel
  exact VMono.bind vmono_pinZeroLevel fun _ => VMono.bind (vmono_internLsNode _) fun _ => vmono_internE _

theorem vmono_bytePreT : VMono bytePreT := by
  unfold bytePreT pinUInt8 pinListNil pinListCons pinUInt8OfNat
  refine VMono.bind (vmono_pinAt _) fun _ => VMono.bind (vmono_constE _) fun _ =>
    VMono.bind (vmono_pinAt _) fun _ => VMono.bind (vmono_constEZero _) fun _ =>
    VMono.bind (vmono_internE _) fun _ => VMono.bind (vmono_pinAt _) fun _ =>
    VMono.bind (vmono_constEZero _) fun _ => VMono.bind (vmono_internE _) fun _ =>
    VMono.bind (vmono_pinAt _) fun _ => VMono.bind (vmono_constE _) fun _ => VMono.pure _

/-- The four handles of the prefix. -/
def dec4 (r : List Word) : EIdx × EIdx × EIdx × EIdx :=
  (decE (r.headD 0), decE (r.tail.headD 0), decE (r.tail.tail.headD 0),
    decE (r.tail.tail.tail.headD 0))

/-- The prefix's four result words are handles. -/
def Res4 (r : List Word) : Prop :=
  HW (r.headD 0) ∧ HW (r.tail.headD 0) ∧ HW (r.tail.tail.headD 0) ∧ HW (r.tail.tail.tail.headD 0)

section calls
variable (p : Prog) (hp : ByteDataProg p) {dn : NIdx → Option ConLeche.Name} {vis : Word}
  {fe : IFEnv} {eb : Word}
include hp

/-- **`const_e_zero` refines `constEZero`** under `CoreS`. -/
theorem cez_call {n : Nat} {m m' : Mem} {a : AState} {M : ModeMaps} {r : List Word}
    (hS : CoreS dn m a vis fe M eb) {w : Word} (hw : HW w)
    (h : callW p n "const_e_zero" [w] m = some (r, m')) :
    CoreRef (constEZero (decI w)) a decH dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (constEZero_specC p hp.cez n _ w) h
  unfold cezW at hW
  bstep hW, h1 : callW p n "pin_word" [53] m => r₁, m₁
  bstep hW, h2 : callW p n "str_ls1" [r₁.headD 0] m₁ => r₂, m₂
  bstep hW, h3 : callW p n "intern_const" [w, r₂.headD 0] m₂ => r₃, m₃
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, hm⟩ := hW
  rw [← hm]
  unfold constEZero
  have c1 := pinZero_call p hp.str hS h1
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  obtain ⟨hm1, -, hr1⟩ := callW_pinWord p hp.str.pinWord n m 53 r₁ m₁ h1
  have c2 := ls1_call p hp.str hS₁ c1.resOk (zero_den hS₁ (by rw [hr1, hm1])) h2
  refine coreRef_bind c2 fun M₂ hS₂ => ?_
  have hd2 := ls1_den p hp.str hS₁ c1.resOk h2 (zero_den hS₁ (by rw [hr1, hm1]))
  have c3 := const_call p hp.str hS₂ hw c2.resOk h3 hd2
  refine ⟨c3.run, c3.after, ?_, by unfold ResH; rw [← hr]; exact c3.resOk⟩
  have := c3.res
  simp only [decH, decLs] at this ⊢
  rw [this, ← hr]
  rfl

/-- **`byte_lit_cons_spine` refines `byteLitConsSpine`** on the bytes at the pool words
`[k, e)`. -/
@[refines ConRon.Arena.byteLitConsSpine]
theorem bspine_call (cons ofNat nilE : Word) (hn : HW nilE) :
    ∀ (xs : List UInt8) (n : Nat) (m m' : Mem) (a : AState) (M : ModeMaps) (k e : Word)
      (r : List Word), CoreS dn m a vis fe M eb →
      sliceL (vpool m) k.toNat (e.toNat - k.toNat) = xs.map UInt8.toUInt64 → k.toNat ≤ e.toNat →
      e.toNat ≤ m.top.toNat →
      callW p n "byte_lit_cons_spine" [cons, ofNat, nilE, k, e] m = some (r, m') →
      CoreRef (byteLitConsSpine (decE cons) (decE ofNat) (decE nilE) xs) a decH dn m vis fe M eb
        r m' := by
  intro xs
  induction xs with
  | nil =>
    intro n m m' a M k e r hS hs hke he h
    cases n with
    | zero => rw [callW_zero] at h; cases h
    | succ n =>
    obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (byteLitConsSpine_spec p hp.spine n _ cons ofNat nilE k e) h
    have hlen := congrArg List.length hs
    rw [sliceL_length] at hlen
    have hle : e ≤ k := UInt64.le_iff_toNat_le.mpr (by simp at hlen; omega)
    simp only [bspineW, hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨hr, hm⟩ := hW
    rw [← hm]
    exact cref_run (v := decE nilE) rfl (coreAfter_refl hS) (by rw [decH, ← hr])
      (by unfold ResH; rw [← hr]; exact hn)
  | cons x xs ih =>
    intro n m m' a M k e r hS hs hke he h
    cases n with
    | zero => rw [callW_zero] at h; cases h
    | succ n =>
    obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (byteLitConsSpine_spec p hp.spine n _ cons ofNat nilE k e) h
    have hlen := congrArg List.length hs
    rw [sliceL_length] at hlen
    simp only [List.length_cons, List.length_map] at hlen
    have hnle : ¬ e ≤ k := fun h' => by
      have := UInt64.le_iff_toNat_le.mp h'; omega
    simp only [bspineW, hnle, ↓reduceIte] at hW
    have htop41 := hS.arena.base.lit.1.top41
    have hk1 : (k + 1).toNat = k.toNat + 1 := by
      rw [UInt64.toNat_add]; have := e.toNat_lt; simp; omega
    bstep hW, h1 : callW p n "byte_lit_cons_spine" [cons, ofNat, nilE, k + 1, e] m => rr, m₁
    have hs' : sliceL (vpool m) (k + 1).toNat (e.toNat - (k + 1).toNat) = xs.map UInt8.toUInt64 := by
      have hd := congrArg (List.drop 1) hs
      have e2 : e.toNat - k.toNat = 1 + (e.toNat - (k.toNat + 1)) := by omega
      rw [e2, sliceL_drop] at hd
      rw [hk1]; simpa using hd
    have c2 := ih n m m₁ a M _ e rr hS hs' (by rw [hk1]; omega) he h1
    -- the byte: the pool below the old top is kept by the spine's run
    obtain ⟨M₁, hS₁, -, hSt₁⟩ := c2.after
    have hx0 : (vpool m)[k.toNat]?.getD 0 = x.toUInt64 := by
      have := congrArg List.head? hs
      rw [show e.toNat - k.toNat = (e.toNat - k.toNat - 1) + 1 by omega] at this
      simpa [sliceL, List.ofFn_succ] using this
    have hx : rdW (m₁.arr64 (tierA POOL (k >>> 40))) (k &&& 1099511627775) = x.toUInt64 := by
      have hk41 : k.toNat < 2 ^ 41 := by omega
      have e1 : rdW (m₁.arr64 (tierA POOL (k >>> 40))) (k &&& 1099511627775) = prd m₁ k := rfl
      rw [e1, ← vpool_getD m₁ k hk41, hSt₁.pool.below k.toNat (by omega), hx0]
    bstep hW, h3 : callW p n "rom_lit" [rdW (m₁.arr64 (tierA POOL (k >>> 40))) (k &&& 1099511627775)] m₁ => lt, m₃
    bstep hW, h4 : callW p n "mk_app" [ofNat, lt.headD 0] m₃ => ch, m₄
    bstep hW, h5 : callW p n "mk_app" [cons, ch.headD 0] m₄ => fw, m₅
    bstep hW, h6 : callW p n "mk_app" [fw.headD 0, rr.headD 0] m₅ => r₆, m₆
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨hr, hm⟩ := hW
    rw [← hm]
    rw [byteLitConsSpine]
    refine coreRef_bind c2 fun M₂ hS₂ => ?_
    have c3 := romLit_call p hp.str hS₂ h3
    rw [hx, UInt8.toNat_toUInt64] at c3
    refine coreRef_bind c3 fun M₃ hS₃ => ?_
    have c4 := app_call p hp.str hS₃ h4
    refine coreRef_bind c4 fun M₄ hS₄ => ?_
    have c5 := app_call p hp.str hS₄ h5
    refine coreRef_bind c5 fun M₅ hS₅ => ?_
    have c6 := app_call p hp.str hS₅ h6
    refine ⟨c6.run, c6.after, ?_, by unfold ResH; rw [← hr]; exact c6.resOk⟩
    have := c6.res
    simp only [decH] at this ⊢
    rw [this, ← hr]

/-- **`byte_lit_data` refines `byteLitData`** at a byte array literal. -/
@[refines ConRon.Arena.byteLitData]
theorem data_call {n : Nat} {m m' : Mem} {a : AState} {M : ModeMaps} {r : List Word}
    (hS : CoreS dn m a vis fe M eb) {h : Word} (hh : HW h) {b : ByteArray}
    (hv : a.store.view (decE h) = some (.lit (.byteArrayVal b)))
    (hc : callW p n "byte_lit_data" [h] m = some (r, m')) :
    CoreRef (byteLitData b) a decH dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at hc; cases hc
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteLitData_spec p hp.data n _ h) hc
  unfold bdataW at hW
  bstep hW, h1 : callW p n "pin_at" [59] m => r₁, m₁
  bstep hW, h2 : callW p n "const_e" [r₁.headD 0] m₁ => r₂, m₂
  bstep hW, h3 : callW p n "pin_at" [8] m₂ => r₃, m₃
  bstep hW, h4 : callW p n "const_e_zero" [r₃.headD 0] m₃ => r₄, m₄
  bstep hW, h5 : callW p n "mk_app" [r₄.headD 0, r₂.headD 0] m₄ => r₅, m₅
  bstep hW, h6 : callW p n "pin_at" [9] m₅ => r₆, m₆
  bstep hW, h7 : callW p n "const_e_zero" [r₆.headD 0] m₆ => r₇, m₇
  bstep hW, h8 : callW p n "mk_app" [r₇.headD 0, r₂.headD 0] m₇ => r₈, m₈
  bstep hW, h9 : callW p n "pin_at" [60] m₈ => r₉, m₉
  bstep hW, h10 : callW p n "const_e" [r₉.headD 0] m₉ => r₁₀, m₁₀
  by_cases g8 : tagW h ≠ 8
  · rw [ite_eq_left g8] at hW; cases hW
  rw [ite_eq_right g8] at hW
  by_cases gs : tierW h ≠ 0 ∧ rdW (m₁₀.arr64 CTL) 1 = 0
  · rw [ite_eq_left gs] at hW; cases hW
  rw [ite_eq_right gs] at hW
  by_cases gb : tcnt m₁₀ LIT (tierW h) ≤ idxW h
  · rw [ite_eq_left gb] at hW; cases hW
  rw [ite_eq_right gb] at hW
  by_cases gk : tfld m₁₀ LIT (tierW h) (idxW h) 0 ≠ 2
  · rw [ite_eq_left gk] at hW; cases hW
  rw [ite_eq_right gk] at hW
  bstep hW, h11 : callW p n "byte_lit_cons_spine" [r₈.headD 0, r₁₀.headD 0, r₅.headD 0,
      tfld m₁₀ LIT (tierW h) (idxW h) 1,
      tfld m₁₀ LIT (tierW h) (idxW h) 1 + tfld m₁₀ LIT (tierW h) (idxW h) 2] m₁₀ => sp, m₁₁
  bstep hW, h12 : callW p n "pin_at" [58] m₁₁ => r₁₂, m₁₂
  bstep hW, h13 : callW p n "const_e_zero" [r₁₂.headD 0] m₁₂ => r₁₃, m₁₃
  bstep hW, h14 : callW p n "mk_app" [r₁₃.headD 0, r₂.headD 0] m₁₃ => r₁₄, m₁₄
  bstep hW, h15 : callW p n "mk_app" [r₁₄.headD 0, sp.headD 0] m₁₄ => r₁₅, m₁₅
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, hm⟩ := hW
  rw [← hm]
  -- the prefix, as one run
  have cpre : CoreRef bytePreT a dec4 dn m vis fe M eb
      [r₂.headD 0, r₈.headD 0, r₁₀.headD 0, r₅.headD 0] m₁₀ Res4 := by
    unfold bytePreT
    have c1 := pinAt_call p hp.str hS (k := 59) rfl h1
    refine coreRef_bind c1 fun M₁ hS₁ => ?_
    have c2 := constE_call p hp.str hS₁ c1.resOk h2
    refine coreRef_bind c2 fun M₂ hS₂ => ?_
    have c3 := pinAt_call p hp.str hS₂ (k := 8) rfl h3
    refine coreRef_bind c3 fun M₃ hS₃ => ?_
    have c4 := cez_call p hp hS₃ c3.resOk h4
    refine coreRef_bind c4 fun M₄ hS₄ => ?_
    have c5 := app_call p hp.str hS₄ h5
    refine coreRef_bind c5 fun M₅ hS₅ => ?_
    have c6 := pinAt_call p hp.str hS₅ (k := 9) rfl h6
    refine coreRef_bind c6 fun M₆ hS₆ => ?_
    have c7 := cez_call p hp hS₆ c6.resOk h7
    refine coreRef_bind c7 fun M₇ hS₇ => ?_
    have c8 := app_call p hp.str hS₇ h8
    refine coreRef_bind c8 fun M₈ hS₈ => ?_
    have c9 := pinAt_call p hp.str hS₈ (k := 60) rfl h9
    refine coreRef_bind c9 fun M₉ hS₉ => ?_
    have c10 := constE_call p hp.str hS₉ c9.resOk h10
    refine coreRef_bind c10 fun M₁₀ hS₁₀ => ?_
    exact coreRef_ret hS₁₀ rfl ⟨c2.resOk, c8.resOk, c10.resOk, c5.resOk⟩
  rw [byteLitData_eq]
  refine coreRef_bind cpre fun M₁ hS₁ => ?_
  have hv₁ : (AM.st bytePreT a).store.view (decE h) = some (.lit (.byteArrayVal b)) :=
    vmono_bytePreT.run (AM.run_of_ok _ _ cpre.run) hv
  have g8' : tagW h = 8 := by simpa using g8
  have hvOK : viewOK m₁₀ h LIT := ⟨gs, by simpa using gb⟩
  obtain ⟨htop, -, -, hbyte⟩ := lit_rec m₁₀ _ hS₁.arena.base h hh hvOK g8' _ hv₁
  obtain ⟨-, hsl⟩ := hbyte b rfl
  have hpool := hS₁.arena.base.lit.1
  have htop' := hpool.top
  have h41 := hpool.top41
  have hoc : (tfld m₁₀ LIT (tierW h) (idxW h) 1 + tfld m₁₀ LIT (tierW h) (idxW h) 2).toNat =
      (tfld m₁₀ LIT (tierW h) (idxW h) 1).toNat + (tfld m₁₀ LIT (tierW h) (idxW h) 2).toNat := by
    rw [UInt64.toNat_add]; omega
  simp only [dec4, List.headD_cons, List.tail_cons]
  unfold byteRestT
  have c11 := bspine_call p hp (r₈.headD 0) (r₁₀.headD 0) (r₅.headD 0) cpre.resOk.2.2.2
    b.data.toList n m₁₀ m₁₁ _ M₁ _ _ sp hS₁ (by rw [hoc, Nat.add_sub_cancel_left, hsl]; rfl)
    (by rw [hoc]; omega) (by rw [hoc]; omega) h11
  refine coreRef_bind c11 fun M₁₁ hS₁₁ => ?_
  have c12 := pinAt_call p hp.str hS₁₁ (k := 58) rfl h12
  refine coreRef_bind c12 fun M₁₂ hS₁₂ => ?_
  have c13 := cez_call p hp hS₁₂ c12.resOk h13
  refine coreRef_bind c13 fun M₁₃ hS₁₃ => ?_
  have c14 := app_call p hp.str hS₁₃ h14
  refine coreRef_bind c14 fun M₁₄ hS₁₄ => ?_
  have c15 := app_call p hp.str hS₁₄ h15
  refine ⟨c15.run, c15.after, ?_, by unfold ResH; rw [← hr]; exact c15.resOk⟩
  have := c15.res
  simp only [decH] at this ⊢
  rw [this, ← hr]

end calls

/-- **`byte_lit_data` refines `byteLitData`** at a byte array literal, from the program's
lookups. -/
theorem byteLitData_ok (p : Prog) (hp : ByteDataProg p) : ByteLitDataOK p := by
  intro n s₀ a₀ dn vis fe M eb h b hS hh hv
  exact CoreSpec.of_call fun r m' hc => data_call p hp hS hh hv hc

end L.Arena
