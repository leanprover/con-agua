module

public import ConAgua.Checker.PrepLeafRef
public import ConAgua.Checker.HoistIndexRef
import ConAgua.Arena.InitLink
public import ConAgua.Arena.StubNamesRefine
public import ConRon.Arena.Frontend.Prelude
public import ConRon.Bridge.Pers
public import ConRon.Bridge.StateOK
import ConRon.Bridge.Specs
import ConRon.Arena.WFProofs
import ConAgua.Arena.DeclStepGo
import ConAgua.L.ModelGen
import ConAgua.Census.Attr
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import Std.WP.Triple.SpecLemmas
import all ConAgua.Checker.Prelude

@[expose] public section

/-!
# The prelude's records are of names the checker knows

`all_builtin` refines the last step of `builtinPreludeE` (`Checker/Prelude.lean`): when it returns,
the twin's `builtinNames` succeeds, in the same state, on a list that a name of every record is in
(`allBuiltin`). The twin's list is the pin table's words (`builtinWords`): the two names that are no
pins of their own are reserved names, which the store holds already.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order
open ConRon.Arena ConRon.Arena.Frontend ConRon.Bridge

namespace L.Checker

open L L.Arena L.Ind L.Front L.Front.Ind L.Stubs

/-! ## The twin's list -/

/-- Interning a name node the store holds in the persistent tier is a read. -/
theorem internNNode_hit {a : AState} {rk : NIdx → Nat} (hwf : NWFAt a.store.ns rk) {v : NNodeView}
    {h : NIdx} (hv : a.store.ns.view h = some v) (hp : h.isPersistent = true) :
    (internNNode v).run a = .ok (h, a) := by
  have hf : a.store.ns.find? v = some h := by
    simp only [NStore.find?, (hwf.consP v h).mpr ⟨hv, hp⟩]
  simp only [internNNode, StateT.run_bind, StateT.run_get, pure_bind, hf]
  rfl

/-- **Interning a name that a persistent handle denotes is a read.** -/
theorem internName_hit {a : AState} {rk : NIdx → Nat} (hwf : NWFAt a.store.ns rk) :
    ∀ (x : ConLeche.Name) {h : NIdx}, denoteN a.store.ns h = some x → h.isPersistent = true →
      (internName x).run a = .ok (h, a) := by
  intro x
  have hview : ∀ {h : NIdx} {y : ConLeche.Name}, denoteN a.store.ns h = some y →
      ∃ v, a.store.ns.view h = some v := fun {h y} hd => by
    cases hv : a.store.ns.view h with
    | some v => exact ⟨v, rfl⟩
    | none => simp [denoteN, denoteNAux, hv] at hd
  induction x with
  | anonymous =>
    intro h hd hp
    obtain ⟨v, hv⟩ := hview hd
    rw [denoteN_unfold hwf hv] at hd
    cases v <;> simp [denoteNView, Option.map_eq_some_iff] at hd
    exact internNNode_hit hwf hv hp
  | str p s ih =>
    intro h hd hp
    obtain ⟨v, hv⟩ := hview hd
    rw [denoteN_unfold hwf hv] at hd
    obtain ⟨q, rfl, hq⟩ := denoteNView_str hd
    have hc := (hwf.childOK h _ hv q (by simp [NNodeView.children])).2.2 hp
    simp only [internName, StateT.run_bind, ih hq hc, except_ok_bind]
    exact internNNode_hit hwf hv hp
  | num p n ih =>
    intro h hd hp
    obtain ⟨v, hv⟩ := hview hd
    rw [denoteN_unfold hwf hv] at hd
    obtain ⟨q, rfl, hq⟩ := denoteNView_num hd
    have hc := (hwf.childOK h _ hv q (by simp [NNodeView.children])).2.2 hp
    simp only [internName, StateT.run_bind, ih hq hc, except_ok_bind]
    exact internNNode_hit hwf hv hp

/-- The words of the names the checker knows, in the twin's order (`builtinNames`): the certified
operations, `String`, the standard and the compiler-trust axioms, the quotients, the reserved names,
`Bool`. -/
def builtinWords (m : Mem) : List Word :=
  [14, 15, 16, 17, 18, 19, 20].map (pinW m) ++ [21, 22, 23, 24, 25, 26, 27, 28].map (pinW m) ++
    boWords m ++ olWords m ++ [43, 44].map (pinW m) ++
    [6, 32, 33, 42, 45, 46].map (pinW m) ++ [47, 71, 68, 69, 5].map (pinW m) ++
    (List.range 16).map (fun i => pinW m (55 + i)) ++ [pinW m 29]

theorem builtinWords_lt {m : Mem} {p : Pins} (hF : PinsFull m p) : ∀ w ∈ builtinWords m, HW w := by
  have h1 : ∀ i, 1 ≤ i → i < 49 → HW (pinW m i) := fun i h1 h2 => by
    have := hF.names_lt (i - 1) (by omega); rwa [show 1 + (i - 1) = i by omega] at this
  have h2 : ∀ i, 55 ≤ i → i < 71 → HW (pinW m i) := fun i h1 h2 => by
    have := hF.reserved_lt (i - 55) (by omega); rwa [show 55 + (i - 55) = i by omega] at this
  have h3 : ∀ i, 73 ≤ i → i < 87 → HW (pinW m i) := fun i h1 h2 => by
    have := hF.lits_lt (i - 73) (by omega); rwa [show 73 + (i - 73) = i by omega] at this
  intro w hw
  simp only [builtinWords, boWords, olWords, List.map_cons, List.map_nil, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hw
  rcases hw with (((((((hw | hw) | hw) | hw) | hw) | hw) | hw) | ⟨i, hi, rfl⟩) | rfl
  · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1 _ (by decide) (by decide)
  · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1 _ (by decide) (by decide)
  · rcases hw with rfl | rfl | rfl <;> exact h3 _ (by decide) (by decide)
  · rcases hw with rfl | rfl <;> exact h1 _ (by decide) (by decide)
  · rcases hw with rfl | rfl <;> exact h1 _ (by decide) (by decide)
  · rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1 _ (by decide) (by decide)
  · rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact h1 _ (by decide) (by decide)
    · exact hF.quotMk_lt
    · exact h2 _ (by decide) (by decide)
    · exact h2 _ (by decide) (by decide)
    · exact h1 _ (by decide) (by decide)
  · exact h2 _ (by omega) (by omega)
  · exact h1 _ (by decide) (by decide)

/-- **The twin's `builtinNames` at a filled pin table is a read of it**: the two names of the list
that are not pins of their own, `Quot.lift` and `Quot.ind`, are reserved names, so interning them
finds them. -/
theorem builtinNames_run {m : Mem} {a : AState} (hF : PinsFull m a.pins) (hok : StateOK a)
    (hp : PinsOK a) (hpers : PersPins a) :
    builtinNames.run a = .ok ((builtinWords m).map decI, a) := by
  obtain ⟨rkE, hE⟩ := hok.wf
  obtain ⟨rkL, hL⟩ := hE.lss.ls
  obtain ⟨rk, hwf⟩ := hL.ns
  have hres : ∀ (hs : List NIdx) (xs : List ConLeche.Name), denoteNL a.store hs xs →
      ∀ i (h : i < hs.length) (h' : i < xs.length), denoteN a.store.ns hs[i] = some xs[i] := by
    intro hs
    induction hs with
    | nil => intro xs _ i h; simp at h
    | cons h0 hs ih =>
      intro xs hd i h h'
      cases xs with
      | nil => simp at h'
      | cons x xs =>
        cases i with
        | zero => exact hd.1
        | succ i => exact ih xs hd.2 i (by simpa using h) (by simpa using h')
  have hq : ∀ i (hi : i < 16) (h' : i < reservedBasisNameValues.length),
      (internName reservedBasisNameValues[i]).run a = .ok (decI (pinW m (55 + i)), a) := fun i hi h' => by
    have hlen : i < a.pins.reserved.length := by rw [hF.reserved]; simpa using hi
    have he : a.pins.reserved[i] = decI (pinW m (55 + i)) := by simp only [hF.reserved]; simp
    have h1 := hres _ _ hp.reserved i hlen h'
    have h2 := hpers.reserved _ (List.getElem_mem hlen)
    rw [he] at h1 h2
    exact internName_hit hwf _ h1 h2
  have hl : (internName ConLeche.quotLiftName).run a = .ok (decI (pinW m 68), a) :=
    hq 13 (by decide) (by decide)
  have hi : (internName ConLeche.quotIndName).run a = .ok (decI (pinW m 69), a) :=
    hq 14 (by decide) (by decide)
  have p5 := pinAt_run hF 5 (by decide)
  have p31 := pinAt_run hF 31 (by decide)
  have p32 := pinAt_run hF 32 (by decide)
  have p41 := pinAt_run hF 41 (by decide)
  have p44 := pinAt_run hF 44 (by decide)
  have p45 := pinAt_run hF 45 (by decide)
  have p46 := pinAt_run hF 46 (by decide)
  have p4 := pinAt_run hF 4 (by decide)
  have p28 := pinAt_run hF 28 (by decide)
  have h1 : certifiedOps.run a = .ok (([14, 15, 16, 17, 18, 19, 20].map (pinW m) ++
      [21, 22, 23, 24, 25, 26, 27, 28].map (pinW m) ++ boWords m ++ olWords m ++
      [43, 44].map (pinW m)).map decI, a) := by
    unfold certifiedOps
    rw [StateT.run_bind, natOpNames_run hF, except_ok_bind, StateT.run_bind, natDivModNames_run hF,
      except_ok_bind, StateT.run_bind, byteOpNames_run hF, except_ok_bind, StateT.run_bind,
      ofListGateNames_run hF, except_ok_bind, StateT.run_bind, reduceOpNames_run hF, except_ok_bind]
    simp only [List.map_append, List.map_map]
    rfl
  have h2 : ∀ out : List NIdx, (certifiedQuots out).run a = .ok (out ++ [decI (pinW m 47)] ++
      [decI (pinW m 71)] ++ [decI (pinW m 68)] ++ [decI (pinW m 69)] ++ [decI (pinW m 5)], a) := by
    intro out
    unfold certifiedQuots
    rw [StateT.run_bind, show pinQuot.run a = _ from p46, except_ok_bind, StateT.run_bind,
      show pinQuotMk.run a = _ from pinAt_run48 hF, except_ok_bind, StateT.run_bind, hl,
      except_ok_bind, StateT.run_bind, hi, except_ok_bind, StateT.run_bind,
      show pinQuotSound.run a = _ from p4, except_ok_bind]
    rfl
  have h3 : certifiedNames.run a = .ok (([14, 15, 16, 17, 18, 19, 20].map (pinW m) ++
      [21, 22, 23, 24, 25, 26, 27, 28].map (pinW m) ++ boWords m ++ olWords m ++
      [43, 44].map (pinW m) ++ [6, 32, 33, 42, 45, 46].map (pinW m) ++
      [47, 71, 68, 69, 5].map (pinW m)).map decI, a) := by
    unfold certifiedNames
    rw [StateT.run_bind, h1, except_ok_bind, StateT.run_bind, show pinString.run a = _ from p5,
      except_ok_bind, StateT.run_bind, show propextName.run a = _ from p31, except_ok_bind,
      StateT.run_bind, show choiceName.run a = _ from p32, except_ok_bind, StateT.run_bind,
      show trustCompilerName.run a = _ from p41, except_ok_bind, StateT.run_bind,
      show ofReduceNatName.run a = _ from p44, except_ok_bind, StateT.run_bind,
      show ofReduceBoolName.run a = _ from p45, except_ok_bind, h2]
    simp
  unfold builtinNames
  rw [StateT.run_bind, h3, except_ok_bind, StateT.run_bind,
    show reservedBasisNames.run a = _ from pinReserved_run hF, except_ok_bind, StateT.run_bind,
    show boolName.run a = _ from p28, except_ok_bind]
  simp only [builtinWords, List.map_append, List.map_map]
  rfl

/-! ## The models -/

/-- The functions outside the prelude stages that `builtin_name` calls. -/
structure BuiltinExt (p : Prog) : Prop where
  non : p.lookup "nat_op_name" = some natOpNameL
  prh : p.lookup "pin_range_has" = some pinRangeHas
  boh : p.lookup "byte_op_has" = some byteOpHas
  olg : p.lookup "of_list_gate_has" = some ofListGateHas
  pin : p.lookup "pin_at" = some pinAtL
  rf : p.lookup "reserved_from" = some reservedFrom
  rc : p.lookup "reserved_contains" = some reservedContains

l_model builtinName_spec (p : Prog) (hp : PrepProg p)
  fns [hp.get "builtin_name" ↦ bNameW]
  specs [callW_spec p n "nat_op_name", callW_spec p n "reserved_contains"]
  grind [arena_grind]

l_model declBuiltinGo_spec (p : Prog) (hp : PrepProg p)
  fns [hp.get "decl_builtin_go" ↦ dBltGoW]
  specs [callW_spec p n "builtin_name"]
  grind [arena_grind]

l_model declBuiltin_spec (p : Prog) (hp : PrepProg p)
  fns [hp.get "decl_builtin" ↦ dBltW]
  specs [callW_spec p n "builtin_name", callW_spec p n "decl_builtin_go"]
  grind [arena_grind]

l_model allBuiltin_spec (p : Prog) (hp : PrepProg p)
  fns [hp.get "all_builtin" ↦ aBltW]
  specs [callW_spec p n "decl_builtin"]
  grind [arena_grind]


/-! ## What the models answer -/

theorem bName_ok {p : Prog} (hx : BuiltinExt p) {n : Nat} {m m' : Mem} {w r : Word}
    (h : bNameW p n m w = some (r, m')) : m' = m ∧
      (r ≠ 0 → ((builtinWords m).map decI).contains (decI w : NIdx) = true) := by
  have hmem : ∀ {w : Word}, w ∈ builtinWords m →
      ((builtinWords m).map decI).contains (decI w : NIdx) = true := fun h =>
    List.contains_iff_mem.mpr (List.mem_map_of_mem h)
  cases n with
  | zero => cases h
  | succ n =>
  simp only [bNameW] at h
  rcases c1 : callW p n "nat_op_name" [w] m with _ | ⟨r1, m1⟩ <;> rw [c1] at h
  · cases h
  obtain ⟨s1, hs1, -, hW1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (non_spec p hx.non hx.prh hx.boh hx.olg hx.pin n _ w) c1
  obtain ⟨e1, -, hiff⟩ := nonW_iff hW1
  obtain rfl : m = m1 := e1.trans hs1
  by_cases h1 : r1.headD 0 ≠ 0
  · rw [bNameW.k_nat_op_name.arm1 _ _ _ _ _ h1] at h
    cases h
    refine ⟨rfl, fun _ => hmem ?_⟩
    simp only [builtinWords, List.mem_append]
    rcases hiff.mp h1 with ⟨i, i1, i2, rfl⟩ | hb | hb
    · have : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨
          i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> simp
    · simp [hb]
    · simp [hb]
  rw [bNameW.k_nat_op_name.arm2 _ _ _ _ _ (Classical.not_not.mp h1)] at h
  rcases c2 : callW p n "reserved_contains" [w] m with _ | ⟨r2, m2⟩ <;> rw [c2] at h
  · cases h
  obtain ⟨s2, hs2, hW2⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (resCont_spec p hx.rf hx.rc n _ w) c2
  obtain rfl : m2 = m := hs2.symm.trans hW2.2.1
  by_cases h2 : r2.headD 0 ≠ 0
  · rw [bNameW.k_reserved_contains.arm1 _ _ _ _ h2] at h
    cases h
    obtain ⟨i, hi, rfl⟩ := (resContW_iff hW2.2.2).2.mp h2
    refine ⟨rfl, fun _ => hmem ?_⟩
    simp only [builtinWords, List.mem_append, List.mem_map, List.mem_range]
    exact .inl (.inr ⟨i, hi, rfl⟩)
  have h2' := Classical.not_not.mp h2
  have e : ∀ k : Word, rdW (m2.arr64 PINS) k = pinW m2 k.toNat := fun _ => rfl
  by_cases h0 : rdW (m2.arr64 PINS) 0 = 0
  · exact absurd h (by simp [bNameW.k_reserved_contains, h0, h2', -List.headD_eq_head?_getD])
  by_cases hc : w = rdW (m2.arr64 PINS) 43 ∨ w = rdW (m2.arr64 PINS) 44 ∨ w = rdW (m2.arr64 PINS) 6 ∨
      w = rdW (m2.arr64 PINS) 32 ∨ w = rdW (m2.arr64 PINS) 33 ∨ w = rdW (m2.arr64 PINS) 42 ∨
      w = rdW (m2.arr64 PINS) 45 ∨ w = rdW (m2.arr64 PINS) 46 ∨ w = rdW (m2.arr64 PINS) 29
  · rw [bNameW.k_reserved_contains.arm2 _ _ _ _ h2' h0 hc] at h
    cases h
    refine ⟨rfl, fun _ => hmem ?_⟩
    simp only [builtinWords, List.mem_append]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e]
  · rw [bNameW.k_reserved_contains.arm3 _ _ _ _ h2' h0 hc] at h
    cases h
    exact ⟨rfl, fun h => absurd rfl h⟩

theorem dBltGo_ok {p : Prog} (hp : PrepProg p) (hx : BuiltinExt p) (n : Nat) :
    ∀ (m m' : Mem) (o c q r : Word) (P : Array Word) (t : Nat) (cs : List IConstantInfo),
    m.arr64 DIND = P → t ≤ (P[0]?.getD 0).toNat → o.toNat ≠ 0 →
    decCIs (trunc P t) (o.toNat + q.toNat) (c.toNat - q.toNat) = some cs →
    dBltGoW p n m o c q = some (r, m') → m' = m ∧
      (r ≠ 0 → ∃ x ∈ cs.map (·.name), ((builtinWords m).map decI).contains x = true) := by
  induction n with
  | zero => intro m m' o c q r P t cs _ _ _ _ h; rw [dBltGoW.eq_1] at h; cases h
  | succ n ih =>
    intro m m' o c q r P t cs hP ht ho hd h
    by_cases hcq : c ≤ q
    · rw [dBltGoW.arm1 _ _ _ _ _ _ hcq] at h
      cases h
      exact ⟨rfl, fun h => absurd rfl h⟩
    have hqc : q.toNat < c.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hcq); omega
    rw [show c.toNat - q.toNat = (c.toNat - q.toNat - 1) + 1 by omega, L.Arena.decCIs_succ] at hd
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hd
    obtain ⟨ci, ⟨pt, hpt, hci⟩, cs', hcs', rfl⟩ := hd
    simp only [nat?, Option.map_eq_some_iff] at hpt
    obtain ⟨pw, hpw, rfl⟩ := hpt
    obtain ⟨hPq, hqt⟩ := L.Arena.trunc_get_some hpw (by omega)
    obtain ⟨w', hw', hw32, hname⟩ := L.Arena.iConstantInfo_name_refines hci
    have hcv1 := CI.cv_le; have hcv0 := CI.cv_pos
    obtain ⟨hPw, hpt⟩ := L.Arena.trunc_get_some hw' (by omega)
    have hP0 : (P[0]?.getD 0).toNat < 2 ^ 64 := UInt64.toNat_lt _
    have e1 : rdW (m.arr64 DIND) (o + q) = pw :=
      hix_rdW (hP ▸ hPq) (by rw [UInt64.toNat_add]; omega)
    have e2 : rdW (m.arr64 DIND) (pw + CI.cv) = w' :=
      hix_rdW (hP ▸ hPw) (by rw [UInt64.toNat_add]; simp; omega)
    rw [dBltGoW.arm2 _ _ _ _ _ _ hcq, e1, e2] at h
    rcases c1 : callW p n "builtin_name" [w'] m with _ | ⟨r1, m1⟩ <;> rw [c1] at h
    · simp [dBltGoW.k_builtin_name] at h
    obtain ⟨s1, hs1, -, hW1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (builtinName_spec p hp n _ w') c1
    obtain ⟨e3, hb⟩ := bName_ok hx hW1
    obtain rfl : m1 = m := hs1.symm.trans e3
    by_cases h1 : r1.headD 0 ≠ 0
    · rw [dBltGoW.k_builtin_name.arm1 _ _ _ _ _ _ _ h1] at h
      cases h
      exact ⟨rfl, fun _ => ⟨ci.name, by simp, by rw [hname]; exact hb h1⟩⟩
    rw [dBltGoW.k_builtin_name.arm2 _ _ _ _ _ _ _ (Classical.not_not.mp h1)] at h
    have hq1 : (q + 1).toNat = q.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    obtain ⟨e4, hr⟩ := ih m1 m' o c (q + 1) r P t cs' hP ht ho
      (by rw [hq1, show o.toNat + (q.toNat + 1) = o.toNat + q.toNat + 1 by omega,
        show c.toNat - (q.toNat + 1) = c.toNat - q.toNat - 1 by omega]; exact hcs') h
    refine ⟨e4, fun h0 => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hr h0
    exact ⟨x, by simp only [List.map_cons]; exact List.mem_cons_of_mem _ hx, hx'⟩

/-- **`decl_builtin(i)`**: a nonzero answer means a name of the record `i` is one the checker
knows. -/
theorem dBlt_ok {p : Prog} (hp : PrepProg p) (hx : BuiltinExt p) {n : Nat} {m m' : Mem} {i r : Word}
    {d : IDeclaration} (hD : DeclAtF (m.arr64 DECL) (m.arr64 DLP) i.toNat d)
    (hok : RecOK (m.arr64 DECL) (m.arr64 DLP) i.toNat) (hi : i.toNat < 2 ^ 59)
    (h : dBltW p n m i = some (r, m')) : m' = m ∧
      (r ≠ 0 → d.names.any ((builtinWords m).map decI).contains = true) := by
  cases n with
  | zero => cases h
  | succ n =>
  have e0 := L.Checker.rdW_dw0 (m.arr64 DECL) i hi
  have e1 := L.Checker.rdW_dw (m.arr64 DECL) i 1 hi (by decide)
  have e2 := L.Checker.rdW_dw (m.arr64 DECL) i 2 hi (by decide)
  have e3 := L.Checker.rdW_dw (m.arr64 DECL) i 3 hi (by decide)
  simp only [UInt64.reduceToNat] at e1 e2 e3
  by_cases hind : ∃ b nP, d = .indDecl b nP
  · obtain ⟨b, nP, rfl⟩ := hind
    obtain ⟨h6, -, t, ht, hb⟩ := hD
    rw [dBltW.arm2 _ _ _ _ (by rw [e0, h6]), e2, e3] at h
    rcases c1 : callW p n "decl_builtin_go" [dw (m.arr64 DECL) i.toNat 2, dw (m.arr64 DECL) i.toNat 3, 0] m
      with _ | ⟨r1, m1⟩ <;> rw [c1] at h
    · cases h
    rw [dBltW.k_builtin_name.arm1] at h
    cases h
    obtain ⟨s1, hs1, -, hW1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (declBuiltinGo_spec p hp n _ _ _ _) c1
    obtain ⟨e4, hr⟩ := dBltGo_ok hp hx n m _ _ _ 0 _ _ t b rfl ht (hok.2 h6).1 (by simpa using hb) hW1
    refine ⟨hs1.symm.trans e4, fun h0 => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hr h0
    exact List.any_eq_true.mpr ⟨x, by rw [pl_names_ind]; exact hx, hx'⟩
  · have hD' := hix_declAtF (fun b nP e => hind ⟨b, nP, e⟩) hD
    obtain ⟨h6, hn⟩ := hix_declAt_names hD'
    rw [dBltW.arm1 _ _ _ _ (by rw [e0]; exact h6), e1] at h
    rcases c1 : callW p n "builtin_name" [dw (m.arr64 DECL) i.toNat 1] m with _ | ⟨r1, m1⟩ <;> rw [c1] at h
    · cases h
    rw [dBltW.k_builtin_name.arm1] at h
    cases h
    obtain ⟨s1, hs1, -, hW1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (builtinName_spec p hp n _ _) c1
    obtain ⟨e4, hr⟩ := bName_ok hx hW1
    exact ⟨hs1.symm.trans e4, fun h0 => by rw [hn]; simpa using hr h0⟩

/-- **`all_builtin(N, i)`**: when it returns, every record from `i` on declares a name the checker
knows. -/
theorem aBlt_ok {p : Prog} (hp : PrepProg p) (hx : BuiltinExt p) {ds : Array IDeclaration} {N : Word}
    (hN : N.toNat = ds.size) (hN59 : ds.size < 2 ^ 59) (n : Nat) :
    ∀ (m m' : Mem) (i r : Word),
    (∀ x (h : x < ds.size), DeclAtF (m.arr64 DECL) (m.arr64 DLP) x ds[x] ∧
      RecOK (m.arr64 DECL) (m.arr64 DLP) x) →
    aBltW p n m N i = some (r, m') → m' = m ∧
      ∀ x (h : x < ds.size), i.toNat ≤ x → ds[x].names.any ((builtinWords m).map decI).contains = true := by
  induction n with
  | zero => intro m m' i r _ h; rw [aBltW.eq_1] at h; cases h
  | succ n ih =>
    intro m m' i r hD h
    by_cases hi : N ≤ i
    · rw [aBltW.arm1 _ _ _ _ _ hi] at h
      cases h
      exact ⟨rfl, fun x hx hix => absurd (UInt64.le_iff_toNat_le.mp hi) (by omega)⟩
    have hiN : i.toNat < ds.size := by
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hi); omega
    rw [aBltW.arm2 _ _ _ _ _ hi] at h
    rcases c1 : callW p n "decl_builtin" [i] m with _ | ⟨r1, m1⟩ <;> rw [c1] at h
    · simp [aBltW.k_decl_builtin] at h
    obtain ⟨s1, hs1, -, hW1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (declBuiltin_spec p hp n _ _) c1
    obtain ⟨e1, hr⟩ := dBlt_ok hp hx (hD _ hiN).1 (hD _ hiN).2 (by omega) hW1
    obtain rfl : m1 = m := hs1.symm.trans e1
    by_cases h0 : r1.headD 0 = 0
    · rw [aBltW.k_decl_builtin.abort1 _ _ _ _ _ _ h0] at h; cases h
    rw [aBltW.k_decl_builtin.arm1 _ _ _ _ _ _ h0] at h
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    obtain ⟨e2, hrest⟩ := ih m1 m' (i + 1) r hD h
    refine ⟨e2, fun x hx hix => ?_⟩
    rcases Nat.lt_or_ge i.toNat x with hl | hl
    · exact hrest x hx (by omega)
    · obtain rfl : x = i.toNat := by omega
      exact hr h0

/-- **`all_builtin` refines the last step of `builtinPreludeE`.** -/
@[refines_part ConRon.Arena.Frontend.allBuiltin "every record, where L returns"]
theorem allBuiltin_twin {p : Prog} (hp : PrepProg p) (hx : BuiltinExt p) {n : Nat} {m m' : Mem}
    {N : Word} {r : List Word} {ds : Array IDeclaration} {a : AState}
    (hc : callW p n "all_builtin" [N, 0] m = some (r, m')) (hN : N.toNat = ds.size)
    (hN59 : ds.size < 2 ^ 59)
    (hD : ∀ x (h : x < ds.size), DeclAtF (m.arr64 DECL) (m.arr64 DLP) x ds[x] ∧
      RecOK (m.arr64 DECL) (m.arr64 DLP) x)
    (hF : PinsFull m a.pins) (hok : StateOK a) (hP : PinsOK a) (hpers : PersPins a) :
    m' = m ∧ ∃ known, builtinNames.run a = .ok (known, a) ∧ allBuiltin known ds.toList = true := by
  obtain ⟨s1, hs1, -, hW1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (allBuiltin_spec p hp n _ _ _) hc
  obtain ⟨e1, hr⟩ := aBlt_ok hp hx hN hN59 n m _ 0 _ hD hW1
  refine ⟨hs1.symm.trans e1, _, builtinNames_run hF hok hP hpers, ?_⟩
  simp only [allBuiltin, List.all_eq_true]
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  simpa using hr i (by simpa using hi) (by simp)

end L.Checker
