module

public import ConAgua.Checker.SorryUse
public import ConAgua.Checker.HoistRef
public import ConAgua.Checker.NoVerdictFns
public import ConAgua.Arena.Verdict
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.ModelGen
import ConAgua.Census.Attr
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import Std.WP.Triple.SpecLemmas
import all ConAgua.Checker.SorryUse

@[expose] public section

/-!
# `undeclared_sorry` against con-ron's look for a use of an undeclared `sorryAx`

`uSorry_ref`: a reject of `undeclared_sorry` is a record that uses `sorryAx` where no earlier record
declares it (`undeclaredAt`); and when no record is passed over (`q = 0`) it returns exactly when
the twin's `firstUndeclaredSorry` finds none. Where records are passed over nothing is claimed about a
return.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order
open ConRon.Arena ConRon.Arena.Frontend

namespace L.Checker

open L L.Arena L.Ind L.Front

/-- **`sorry_early_e` is its model `sEarlyEW`** (generated; reads only). -/
l_model sorryEarlyE_spec (p : Prog) (hp : SorryProg p)
  fns [hp.get "sorry_early_e" ↦ sEarlyEW ro]
  specs []
  grind [arena_grind]
  extra [evalE_tagE, evalE_idxE, evalE_idxAE]

/-- **`sorry_early` is its model `sEarlyW`** (generated; reads only). -/
l_model sorryEarly_spec (p : Prog) (hp : SorryProg p)
  fns [hp.get "sorry_early" ↦ sEarlyW ro]
  specs [sorryEarlyE_spec p hp n]
  grind [arena_grind]

/-- **`sorry_lines` is its model `sLinesW`** (generated). -/
l_model sorryLines_spec (p : Prog) (hp : SorryProg p)
  fns [hp.get "sorry_lines" ↦ sLinesW]
  specs []
  grind [arena_grind]
  extra [L.st64, evalE_tld, tld, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_tagE]

/-- **`undeclared_sorry_go` is its model `uSorryGoE`**, both outcomes (generated). -/
l_model undeclaredSorryGo_specE (p : Prog) (hp : SorryProg p)
  fns [hp.get "undeclared_sorry_go" ↦ uSorryGoE]
  specs [callW_spec p n "sorry_early", callW_spec p n "hoist_deps_of"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE] unified nv [closedNV p nvFns = true, nv_mem]

/-- **`undeclared_sorry` is its model `uSorryE`**, both outcomes (generated). -/
l_model undeclaredSorry_specE (p : Prog) (hp : SorryProg p)
  fns [hp.get "undeclared_sorry" ↦ uSorryE]
  specs [callW_spec p n "pin_at", callW_spec p n "hn_clear", callW_spec p n "hoist_ins",
    callW_spec p n "iw_alloc", callW_spec p n "hoist_zero", callW_spec p n "sorry_lines"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE] unified nv [closedNV p nvFns = true, nv_mem]

/-! ## The notes at the index of one name -/

/-- **One note at the index `{sa ↦ 1}`**, for the operation at `0` and the record `2`: a push when
the name is `sa` and is not marked yet, nothing otherwise. -/
theorem sNote_ok {sa : NIdx} {m m' : Mem} {tg ws sp sp' w : Word}
    (hx : NixR m ((∅ : Std.HashMap NIdx Nat).insert sa 1)) (hw : HW w)
    (h : hNoteW m w 0 2 tg ws sp = some (sp', m')) :
    (decI w = sa ∧ rdW (m.arr64 IW) (tg + 1) = 0 ∧ sp' = sp + 1 ∧
      m' = (m.set64 IW (tg + 1) 1).set64 IW (ws + sp) 1) ∨
    ((decI w ≠ sa ∨ rdW (m.arr64 IW) (tg + 1) ≠ 0) ∧ sp' = sp ∧ m' = m) := by
  unfold hNoteW at h
  rcases hi : hIxW m w with _ | ⟨r, m₁⟩ <;> rw [hi] at h
  · cases h
  obtain ⟨rfl, hr⟩ := hoistIx_ok m m₁ w r _ hx hw hi
  have e2 : tg + 2 - 1 = tg + 1 := by
    rw [UInt64.sub_eq_add_neg, UInt64.add_assoc]; rfl
  by_cases hs : decI w = sa
  · have hr2 : r = 2 := by rw [hr, hs]; simp [tgW]
    subst hr2
    by_cases h0 : rdW (m₁.arr64 IW) (tg + 1) = 0
    · rw [hNoteW.k_hoist_ix.arm1 _ _ _ _ _ _ _ ⟨by decide, by decide, by decide, by rw [e2]; exact h0⟩] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨hs, h0, rfl, by rw [e2]; rfl⟩
    · rw [hNoteW.k_hoist_ix.arm2 _ _ _ _ _ _ _ (fun hc => h0 (by rw [← e2]; exact hc.2.2.2))] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨.inr h0, rfl, rfl⟩
  · have hr0 : r = 0 := by
      rw [hr, Std.HashMap.getElem?_insert]
      simp [tgW, show ¬ sa = decI w from fun e => hs e.symm]
    subst hr0
    rw [hNoteW.k_hoist_ix.arm2 _ _ _ _ _ _ _ (fun hc => hc.1 rfl)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨.inl hs, rfl, rfl⟩

/-- Once the name is marked, the notes push nothing more. -/
theorem sNotes_marked {sa : NIdx} {tg ws : Word} : ∀ (ns : List Word) {m m' : Mem} {sp sp' : Word},
    NixR m ((∅ : Std.HashMap NIdx Nat).insert sa 1) → rdW (m.arr64 IW) (tg + 1) ≠ 0 →
    (∀ w ∈ ns, HW w) → notesW m 0 2 tg ws sp ns = some (sp', m') → sp' = sp
  | [], m, m', sp, sp', _, _, _, h => by
    simp only [notesW, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
  | w :: ns, m, m', sp, sp', hx, hm, hw, h => by
    simp only [notesW] at h
    rcases h1 : hNoteW m w 0 2 tg ws sp with _ | ⟨sp1, m1⟩ <;> rw [h1] at h
    · cases h
    rcases sNote_ok hx (hw w (by simp)) h1 with ⟨-, h0, -⟩ | ⟨-, rfl, rfl⟩
    · exact absurd h0 hm
    · exact sNotes_marked ns hx hm (fun w hw' => hw w (by simp [hw'])) h

/-- **The notes at the index `{sa ↦ 1}` tell whether `sa` is among the names**: the stack stays
empty, and the memory as it is, when it is not; it is not empty when it is. -/
theorem sNotes_ok {sa : NIdx} {tg ws : Word} : ∀ (ns : List Word) {m m' : Mem} {sp' : Word},
    NixR m ((∅ : Std.HashMap NIdx Nat).insert sa 1) → rdW (m.arr64 IW) (tg + 1) = 0 →
    (tg + 1).toNat < (m.arr64 IW).size →
    (∀ w ∈ ns, HW w) → notesW m 0 2 tg ws 0 ns = some (sp', m') →
    (sa ∉ ns.map (decI : Word → NIdx) ∧ sp' = 0 ∧ m' = m) ∨
      (sa ∈ ns.map (decI : Word → NIdx) ∧ sp' ≠ 0)
  | [], m, m', sp', _, _, _, _, h => by
    simp only [notesW, Option.some.injEq, Prod.mk.injEq] at h
    exact .inl ⟨by simp, h.1.symm, h.2.symm⟩
  | w :: ns, m, m', sp', hx, hm, hsz, hw, h => by
    simp only [notesW] at h
    rcases h1 : hNoteW m w 0 2 tg ws 0 with _ | ⟨sp1, m1⟩ <;> rw [h1] at h
    · cases h
    rcases sNote_ok hx (hw w (by simp)) h1 with ⟨hs, -, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩
    · have hf : MemFrame [IW] [] m ((m.set64 IW (tg + 1) 1).set64 IW (ws + 0) 1) :=
        (MemFrame.set64 _ IW (by decide) _ _).trans (MemFrame.set64 _ IW (by decide) _ _)
      have hx' := memoRV_frame hnSch hnSch_wf nmKey _ [IW] [] (by decide) (by decide) _ _ hf
        (fun _ _ h => h) _ hx
      have hr1 : rdW (((m.set64 IW (tg + 1) 1).set64 IW (ws + 0) 1).arr64 IW) (tg + 1) = 1 := by
        rw [rdW_set64, rdW_set64]
        simp only [true_and]
        split <;> simp_all
      have := sNotes_marked ns hx' (by rw [hr1]; decide) (fun w hw' => hw w (by simp [hw'])) h
      exact .inr ⟨by simp [hs], by rw [this]; decide⟩
    · have hs : decI w ≠ sa := hs.resolve_right (fun h => h hm)
      rcases sNotes_ok ns hx hm hsz (fun w hw' => hw w (by simp [hw'])) h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact .inl ⟨by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨fun e => hs e.symm, h1⟩, h2, h3⟩
      · exact .inr ⟨by simp only [List.map_cons, List.mem_cons]; exact .inr h1, h2⟩

/-! ## The records -/

/-- The record `k` declares `sorryAx`, by its kind and name words. -/
theorem declaresSorry_iff {D P : Array Word} {k sa : Word} {d : IDeclaration} (hk : k.toNat < 2 ^ 59)
    (hD : DeclAtF D P k.toNat d) (hok : RecOK D P k.toNat) (hsa : HW sa) :
    (rdW D (1 + 8 * k) = 1 ∧ rdW D (1 + 8 * k + 1) = sa) ↔ declaresSorry (decI sa) d = true := by
  have e0 := L.Checker.rdW_dw0 D k hk
  have e1 := L.Checker.rdW_dw D k 1 hk (by decide)
  simp only [UInt64.reduceToNat] at e1
  rw [e0, e1]
  cases d with
  | axiomDecl cv =>
    obtain ⟨h1, hn, -⟩ : dw D k.toNat 0 = 1 ∧ CVAt D P k.toNat cv := hD
    have h32 := (hok.1 (by rw [h1]; decide)).1
    simp only [h1, true_and, declaresSorry, beq_iff_eq, ← hn]
    exact ⟨fun e => by rw [e], fun e => decI_inj h32 hsa e⟩
  | indDecl b nP =>
    obtain ⟨h6, -⟩ := hD
    simp [declaresSorry, h6]
  | _ =>
    have h := hD.1
    simp [declaresSorry, h]

/-- What the walk over the records needs and keeps. -/
structure SorryEnv (m : Mem) (a : AState) (ds : Array IDeclaration) (sa tg : Word) : Prop where
  arena : ArenaR m a
  seen : ∃ s, SeenR m s
  nix : NixR m ((∅ : Std.HashMap NIdx Nat).insert (decI sa) 1)
  mark : rdW (m.arr64 IW) (tg + 1) = 0
  room : (tg + 1).toNat < (m.arr64 IW).size
  recs : ∀ x (h : x < ds.size), DeclAtF (m.arr64 DECL) (m.arr64 DLP) x ds[x] ∧
    RecOK (m.arr64 DECL) (m.arr64 DLP) x

theorem SorryEnv.frame {m m' : Mem} {a : AState} {ds : Array IDeclaration} {sa tg : Word}
    (h : SorryEnv m a ds sa tg) (hf : MemFrame [HSEEN] [73, 74] m m') (hs : ∃ s, SeenR m' s) :
    SorryEnv m' a ds sa tg := by
  have hI : m'.arr64 IW = m.arr64 IW := hf.arr IW (by decide) (by decide)
  refine ⟨frame_ext' hf h.arena, hs, memoRV_frame hnSch hnSch_wf nmKey _ [HSEEN] [73, 74]
    (by decide) (by decide) m m' hf (fun _ _ h => h) _ h.nix, by rw [hI]; exact h.mark,
    by rw [hI]; exact h.room, ?_⟩
  rw [hf.arr DECL (by decide) (by decide), hf.arr DLP (by decide) (by decide)]
  exact h.recs

/-! ## The records that are passed over -/

/-- No record is passed over: the limits are zero. -/
def Lim0 (m : Mem) (lm : Word) : Prop := ∀ g : Word, g.toNat < 16 → rdW (m.arr64 IW) (lm + g) = 0

theorem tagW_lt16 (h : Word) : (tagW h).toNat < 16 := by rw [tagW_toNat]; split <;> omega

theorem sEarlyE_zero {m : Mem} {e lm r : Word} (h0 : Lim0 m lm) (h : sEarlyEW m e lm = some r) :
    r = 0 := by
  have hj : ∀ x, sEarlyEW.j1 lm (tagW e) x m = some 0 := fun x => by
    rw [sEarlyEW.j1, h0 _ (tagW_lt16 e), ite_eq_right (by simp [UInt64.lt_iff_toNat_lt])]
  unfold sEarlyEW at h
  split at h <;> · rw [hj] at h; cases h; rfl

theorem sEarly_zero {m : Mem} {x lm r : Word} (h0 : Lim0 m lm) (h : sEarlyW m x lm = some r) :
    r = 0 := by
  unfold sEarlyW at h
  split at h
  · cases h; rfl
  rcases h1 : sEarlyEW m (rdW (m.arr64 DECL) (x + 4)) lm with _ | r1 <;> rw [h1] at h
  · cases h
  obtain rfl := sEarlyE_zero h0 h1
  simp only [sEarlyW.k_sorry_early_e, ite_true] at h
  cases h; rfl

/-- `sorry_lines` writes `IW` only. -/
theorem sLines_frame (n : Nat) : ∀ (m m' : Mem) (sa lm i N r : Word),
    sLinesW n m sa lm i N = some (r, m') → MemFrame [IW] [] m m' := by
  induction n with
  | zero => intro m m' sa lm i N r h; rw [sLinesW.eq_1] at h; cases h
  | succ n ih =>
    intro m m' sa lm i N r h
    have h2 : ∀ g x, sLinesW.j2 n sa lm i N g x m = some (r, m') → MemFrame [IW] [] m m' := by
      intro g x h
      by_cases hc : rdW (m.arr64 IW) (lm + g) ≤ x
      · rw [sLinesW.j2.arm1 _ _ _ _ _ _ _ _ hc, sLinesW.j3.eq_1] at h
        exact (MemFrame.set64 _ IW (by decide) _ _).trans (ih _ _ _ _ _ _ _ h)
      · rw [sLinesW.j2.arm2 _ _ _ _ _ _ _ _ hc, sLinesW.j3.eq_1] at h
        exact ih _ _ _ _ _ _ _ h
    have h1 : ∀ w g x, sLinesW.j1 n sa lm i N w g x m = some (r, m') → MemFrame [IW] [] m m' := by
      intro w g x h
      by_cases hc : g = 4
      · rw [sLinesW.j1.arm1 _ _ _ _ _ _ _ _ _ hc] at h; exact h2 _ _ h
      · rw [sLinesW.j1.arm2 _ _ _ _ _ _ _ _ _ hc] at h; exact h2 _ _ h
    by_cases hN : N ≤ i
    · rw [sLinesW.arm1 _ _ _ _ _ _ hN] at h; cases h; exact MemFrame.refl _ _ _
    by_cases h3 : tagW (rdW (m.arr64 EID) (i >>> 1) >>> ((i &&& 1) <<< 5) &&& 4294967295) = 3
    · by_cases h4 : tfld m CONST (tierW (rdW (m.arr64 EID) (i >>> 1) >>> ((i &&& 1) <<< 5) &&& 4294967295))
          (idxW (rdW (m.arr64 EID) (i >>> 1) >>> ((i &&& 1) <<< 5) &&& 4294967295)) 0 = sa
      · rw [sLinesW.arm2 _ _ _ _ _ _ hN h3 h4] at h; cases h; exact MemFrame.refl _ _ _
      · rw [sLinesW.arm3 _ _ _ _ _ _ hN h3 h4] at h; exact h1 _ _ _ h
    · rw [sLinesW.arm4 _ _ _ _ _ _ hN h3] at h; exact h1 _ _ _ h

/-! ## The walk over the records -/

/-- What a reject says about the records: one uses `sa`, and none before it declares it. -/
def SorryAt (a : AState) (ds : Array IDeclaration) (sa : NIdx) (i : Nat) : Prop :=
  ∃ d, ds[i]? = some d ∧ (usesSorryAx IDeclaration.usedConsts sa d).run a = .ok (true, a) ∧
    (ds.toList.take i).any (declaresSorry sa) = false

/-- **`undeclared_sorry_go`, both outcomes**: a reject is a record that uses `sorryAx` before it is
declared; when no record is passed over it returns when the twin finds no such record and rejects
when it finds one. -/
theorem uSorryGo_ref (p : Prog) (hp : SorryProg p) (hh : HoistProg p) {a : AState}
    {ds : Array IDeclaration} {sa N lm tg ws : Word} (hsa : HW sa) (hN : N.toNat = ds.size)
    (hN59 : ds.size < 2 ^ 59) (n : Nat) :
    ∀ (m : Mem) (k : Word), SorryEnv m a ds sa tg → k.toNat ≤ ds.size →
    (ds.toList.take k.toNat).any (declaresSorry (decI sa)) = false →
    RefC True (uSorryGoE p n m sa N lm tg ws k)
      (fun x => MemFrame [HSEEN] [73, 74] m x.2 ∧ (∃ s, SeenR x.2 s) ∧
        (Lim0 m lm → (firstUndeclaredSorryGo IDeclaration.usedConsts (decI sa)
          (ds.toList.drop k.toNat) k.toNat).run a = .ok (none, a)))
      (fun e => e.cls ≠ 0 → e.cls = 1 ∧ (∃ i, SorryAt a ds (decI sa) i) ∧
        (Lim0 m lm → ∃ i, (firstUndeclaredSorryGo IDeclaration.usedConsts (decI sa)
          (ds.toList.drop k.toNat) k.toNat).run a = .ok (some i, a))) := by
  induction n with
  | zero => intro m k _ _ _; rw [uSorryGoE.eq_1]; exact fun _ h => absurd (by simp) h
  | succ n ih =>
    intro m k hE hk hdecl
    by_cases hnk : N ≤ k
    · rw [uSorryGoE.arm1 _ _ _ _ _ _ _ _ _ hnk]
      have : ds.toList.drop k.toNat = [] := List.drop_eq_nil_of_le (by
        have := UInt64.le_iff_toNat_le.mp hnk; simp; omega)
      rw [this]
      exact ⟨MemFrame.refl _ _ _, hE.seen, fun _ => rfl⟩
    have hkl : k.toNat < ds.size := by
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hnk); omega
    obtain ⟨hD, hok⟩ := hE.recs _ hkl
    have hdrop : ds.toList.drop k.toNat = ds[k.toNat] :: ds.toList.drop (k.toNat + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hkl)]; simp
    have hiff := declaresSorry_iff (sa := sa) (by omega) hD hok hsa
    rw [hdrop]
    simp only [firstUndeclaredSorryGo]
    by_cases hd : declaresSorry (decI sa) ds[k.toNat] = true
    · rw [uSorryGoE.arm2 _ _ _ _ _ _ _ _ _ hnk (hiff.mpr hd)]
      simp only [hd, ite_true]
      exact ⟨MemFrame.refl _ _ _, hE.seen, fun _ => rfl⟩
    rw [uSorryGoE.arm3 _ _ _ _ _ _ _ _ _ hnk (fun h => hd (hiff.mp h))]
    simp only [hd, Bool.false_eq_true, ite_false]
    have hk1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hdecl1 : (ds.toList.take (k + 1).toNat).any (declaresSorry (decI sa)) = false := by
      rw [hk1, List.take_succ_eq_append_getElem (by simpa using hkl), List.any_append, hdecl]
      simpa using hd
    -- whether the record is passed over
    rcases c0 : callW p n "sorry_early" [1 + 8 * k, lm] m with _ | ⟨r0, m0⟩
    · simp only [liftE_none, uSorryGoE.k_sorry_early]
      exact fun _ h => absurd (by simp) h
    obtain ⟨s0, hs0, -, hm0, hr0⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (sorryEarly_spec p hp n _ _ _) c0
    obtain rfl : m0 = m := hs0.symm.trans hm0
    simp only [liftE_some]
    by_cases h0 : r0.headD 0 = 0
    case neg =>
      rw [uSorryGoE.k_sorry_early.arm2 _ _ _ _ _ _ _ _ _ _ _ h0, uSorryGoE.j1.eq_1]
      have hno : ¬ Lim0 m0 lm := fun h => h0 (sEarly_zero h hr0)
      exact (ih m0 (k + 1) hE (by omega) hdecl1).mono
        (fun v ⟨h1, h2, _⟩ => ⟨h1, h2, fun h => absurd h hno⟩)
        (fun e _ h he => ⟨(h he).1, (h he).2.1, fun h => absurd h hno⟩)
    rw [uSorryGoE.k_sorry_early.arm1 _ _ _ _ _ _ _ _ _ _ _ h0]
    rcases c1 : callW p n "hoist_deps_of" [2, 0, 1 + 8 * k, tg, ws, 0] m0 with _ | ⟨r1, m1⟩
    · simp only [liftE_none, uSorryGoE.k_hoist_deps_of]
      exact fun _ h => absurd (by simp) h
    obtain ⟨s1, hs1, -, hW1⟩ := triple_of_callW (s₀ := ⟨m0, Locals.init []⟩)
      (hoistDepsOf_spec p hh n _ _ _ _ _ _ _) c1
    simp only at hs1 hW1
    rw [hs1] at hW1
    obtain ⟨ns, hrun, hlt, hseen, mn, hnotes, hfr⟩ := hoistDepsOf_ok n m0 m1 a 2 0 k tg ws 0 _ _
      hE.arena hE.seen (by omega) hD hok hW1
    have hus : (usesSorryAx IDeclaration.usedConsts (decI sa) ds[k.toNat]).run a =
        .ok (decide ((decI sa : NIdx) ∈ ns.map (decI : Word → NIdx)), a) := by
      simp only [usesSorryAx, StateT.run_bind, hrun, except_ok_bind]
      simp only [StateT.run_pure, List.contains_toArray]
      rw [show (ns.map (decI : Word → NIdx)).contains (decI sa) =
        decide ((decI sa : NIdx) ∈ ns.map (decI : Word → NIdx)) from by
          simp [List.contains_eq_mem]]
      rfl
    simp only [liftE_some, StateT.run_bind, hus, except_ok_bind]
    rcases sNotes_ok ns hE.nix hE.mark hE.room hlt hnotes with ⟨hno, h0, rfl⟩ | ⟨hyes, h0⟩
    · rw [uSorryGoE.k_hoist_deps_of.arm1 _ _ _ _ _ _ _ _ _ _ h0, uSorryGoE.j1.eq_1]
      have hrec := ih m1 (k + 1) (hE.frame hfr hseen) (by omega) hdecl1
      have hL : Lim0 mn lm → Lim0 m1 lm := fun h g hg => by
        rw [hfr.arr IW (by decide) (by decide)]; exact h g hg
      rw [hk1] at hrec
      simp only [hno, decide_false, Bool.false_eq_true, ite_false]
      exact hrec.mono (fun v ⟨h1, h2, h3⟩ => ⟨hfr.trans h1, h2, fun h => h3 (hL h)⟩)
        (fun e _ h he => ⟨(h he).1, (h he).2.1, fun hl => (h he).2.2 (hL hl)⟩)
    · rw [uSorryGoE.k_hoist_deps_of.abort1 _ _ _ _ _ _ _ _ _ _ h0]
      simp only [hyes, decide_true, ite_true]
      refine fun _ _ => ⟨by decide, ⟨k.toNat, ds[k.toNat], by simp [hkl], ?_, hdecl⟩,
        fun _ => ⟨k.toNat, rfl⟩⟩
      rw [hus, decide_eq_true hyes]

/-- **`undeclared_sorry(q)`, both outcomes**. A reject is a record that uses a `sorryAx` no earlier one
declares (`undeclaredAt`). At `q = 0` it returns when the twin's `firstUndeclaredSorry` finds no
record, and rejects when that finds one. The twin's state does not change. -/
theorem uSorry_ref (p : Prog) (hp : SorryProg p) (hh : HoistProg p) (hx : HoistExt p) {a : AState}
    {ds : Array IDeclaration} {m : Mem} (hA : ArenaR m a) (hseen : ∃ s, SeenR m s)
    (hnix : ∃ idx, NixR m idx) (hI : IWOK m) (hP : PinsR m a.pins)
    (hD : ∀ x (h : x < ds.size), DeclAtF (m.arr64 DECL) (m.arr64 DLP) x ds[x] ∧
      RecOK (m.arr64 DECL) (m.arr64 DLP) x)
    (hN : (rdW (m.arr64 DECL) 0).toNat = ds.size) (hN59 : ds.size < 2 ^ 59) (n : Nat) (q : Word) :
    RefC (closedNV p nvFns = true) (uSorryE p n m q)
      (fun x => MemFrame [IW, HSEEN, HNIX] [73, 74, 75, 76, 200] m x.2 ∧ (∃ s, SeenR x.2 s) ∧
        (∃ idx, NixR x.2 idx) ∧ IWOK x.2 ∧
        (q = 0 → (firstUndeclaredSorry IDeclaration.usedConsts ds).run a = .ok (none, a)))
      (fun e => e.cls ≠ 0 → e.cls = 1 ∧
        (∃ i, (undeclaredAt IDeclaration.usedConsts ds i).run a = .ok (true, a)) ∧
        (q = 0 → ∃ i, (firstUndeclaredSorry IDeclaration.usedConsts ds).run a = .ok (some i, a))) := by
  have z0 : ∀ {Ok : Word × Mem → Prop} {C : Err → Prop}, RefC (closedNV p nvFns = true)
      (.error .oob : Except Err (Word × Mem)) Ok (fun e => e.cls ≠ 0 → C e) :=
    fun _ h => absurd (by simp) h
  cases n with
  | zero => exact fun _ h => absurd (by simp) h
  | succ n =>
  simp only [uSorryE]
  -- `sorryAx`'s name
  rcases c1 : callW p n "pin_at" [12] m with _ | ⟨r1, m1⟩
  · simp only [liftE_none, uSorryE.k_pin_at]; exact z0
  obtain ⟨s1, hs1, hm1, -, hsa, hpin⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p (hx.get "pin_at") n _ a hP 12) c1
  obtain rfl : m1 = m := hs1.symm.trans hm1
  have hpin' : pinSorryAx.run a = .ok (decI (r1.headD 0), a) := hpin
  simp only [liftE_some, uSorryE.k_pin_at]
  -- the index of the one name
  rcases c2 : callW p n "hn_clear" [] m1 with _ | ⟨r2, m2⟩
  · simp only [liftE_none, uSorryE.k_hn_clear]; exact z0
  obtain ⟨s2, hs2, -, h2, hm2⟩ := triple_of_callW (s₀ := ⟨m1, Locals.init []⟩)
    (memoClearG_spec hnSch p _ (hh.get "hn_clear") n _) c2
  obtain rfl : m2 = mclearG hnSch m1 := hs2.symm.trans hm2
  simp only [liftE_some, uSorryE.k_hn_clear]
  obtain ⟨idx₀, hR₀⟩ := hnix
  have hf2 := mclearG_frame hnSch m1
  have hR2 : NixR (mclearG hnSch m1) ∅ := memoRV_clear hnSch hnSch_wf nmKey _ m1 idx₀ hR₀ h2
  rcases c3 : callW p n "hoist_ins" [r1.headD 0, 1] (mclearG hnSch m1) with _ | ⟨r3, m3⟩
  · simp only [liftE_none, uSorryE.k_hoist_ins]; exact z0
  obtain ⟨s3, hs3, -, hW3⟩ := triple_of_callW (s₀ := ⟨mclearG hnSch m1, Locals.init []⟩)
    (hoistIns_spec p hh n _ _ _) c3
  rw [hs3] at hW3
  simp only [liftE_some, uSorryE.k_hoist_ins]
  obtain ⟨hR3, hf3⟩ := hIns_ok _ _ _ _ _ _ hR2 hsa (by decide) hW3
  have hR3 : NixR m3 ((∅ : Std.HashMap NIdx Nat).insert (decI (r1.headD 0)) 1) := by simpa using hR3
  have hf13 : MemFrame [HNIX] [75, 76] m1 m3 := (hf2.mono (by simp) (by simp)).trans hf3
  have hI3 : IWOK m3 := IWOK.of_keep hf13 (by decide) (by decide) hI
  -- the limits, the targets and the stack
  rcases cl : callW p n "iw_alloc" [16] m3 with _ | ⟨rl, ml⟩
  · simp only [liftE_none, uSorryE.k_iw_alloc]; exact z0
  obtain ⟨sl, hsl, -, hWl⟩ := triple_of_callW (s₀ := ⟨m3, Locals.init []⟩)
    (iwAlloc_specW p (hx.get "iw_alloc") n _ _) cl
  rw [hsl] at hWl
  obtain ⟨hAl, hlm, htopl, -⟩ := allocW_afr hWl hI3
  simp only [liftE_some, uSorryE.k_iw_alloc]
  rcases c4 : callW p n "iw_alloc" [2] ml with _ | ⟨r4, m4⟩
  · simp only [liftE_none, uSorryE.k_iw_alloc_2]; exact z0
  obtain ⟨s4, hs4, -, hW4⟩ := triple_of_callW (s₀ := ⟨ml, Locals.init []⟩)
    (iwAlloc_specW p (hx.get "iw_alloc") n _ _) c4
  rw [hs4] at hW4
  obtain ⟨hA4, htg, -, hroom4⟩ := allocW_afr hW4 hAl.ok
  simp only [liftE_some, uSorryE.k_iw_alloc_2]
  rcases c5 : callW p n "iw_alloc" [1] m4 with _ | ⟨r5, m5⟩
  · simp only [liftE_none, uSorryE.k_iw_alloc_3]; exact z0
  obtain ⟨s5, hs5, -, hW5⟩ := triple_of_callW (s₀ := ⟨m4, Locals.init []⟩)
    (iwAlloc_specW p (hx.get "iw_alloc") n _ _) c5
  rw [hs5] at hW5
  obtain ⟨hA5, -, -, -⟩ := allocW_afr hW5 hA4.ok
  simp only [liftE_some, uSorryE.k_iw_alloc_3]
  have hf35 : MemFrame [IW] [200] m3 m5 := (hAl.fr.trans hA4.fr).trans hA5.fr
  have hszl : (ml.arr64 IW).size = (m5.arr64 IW).size := ((hA4.fr.trans hA5.fr).size IW).symm
  have hsz64 : (m5.arr64 IW).size < 2 ^ 64 := by have := hA5.ok.iwSize; omega
  simp only [UInt64.reduceToNat] at hlm htopl htg hroom4
  have htg1 : (r4.headD 0 + 1).toNat = iwTop ml + 1 := by
    rw [UInt64.toNat_add, htg]; simp; omega
  -- no limit yet
  rcases c6 : callW p n "hoist_zero" [rl.headD 0, 16, 0] m5 with _ | ⟨r6, m6⟩
  · simp only [liftE_none, uSorryE.k_hoist_zero]; exact z0
  obtain ⟨s6, hs6, -, hW6⟩ := triple_of_callW (s₀ := ⟨m5, Locals.init []⟩)
    (hoistZero_spec p hh n _ _ _ _) c6
  rw [hs6] at hW6
  obtain ⟨hf6, hz6⟩ := hZero_ok _ _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega) hsz64 hW6
  have hL6 : Lim0 m6 (rl.headD 0) := fun g hg => by
    have := hz6 ((rl.headD 0).toNat + g.toNat) (by omega)
    rw [ite_eq_left (by simp only [UInt64.reduceToNat]; omega), rd] at this
    rwa [show rl.headD 0 + g = UInt64.ofNat ((rl.headD 0).toNat + g.toNat) from by simp]
  -- the walk, from any limits
  have hj : ∀ m7, MemFrame [IW] [] m5 m7 → (q = 0 → Lim0 m7 (rl.headD 0)) →
      RefC (closedNV p nvFns = true)
        (uSorryE.j1 p n (r1.headD 0) (rl.headD 0) (r4.headD 0) (r5.headD 0) m7)
        (fun x => MemFrame [IW, HSEEN, HNIX] [73, 74, 75, 76, 200] m1 x.2 ∧ (∃ s, SeenR x.2 s) ∧
          (∃ idx, NixR x.2 idx) ∧ IWOK x.2 ∧
          (q = 0 → (firstUndeclaredSorry IDeclaration.usedConsts ds).run a = .ok (none, a)))
        (fun e => e.cls ≠ 0 → e.cls = 1 ∧
          (∃ i, (undeclaredAt IDeclaration.usedConsts ds i).run a = .ok (true, a)) ∧
          (q = 0 → ∃ i, (firstUndeclaredSorry IDeclaration.usedConsts ds).run a =
            .ok (some i, a))) := by
    intro m7 hf57 hL7
    simp only [uSorryE.j1]
    have hs7 : (m7.arr64 IW).size = (m5.arr64 IW).size := hf57.size IW
    have hf78 : MemFrame [IW] [] m7 (m7.set64 IW (r4.headD 0 + 1) 0) :=
      MemFrame.set64 _ IW (by decide) _ _
    have hin : (r4.headD 0 + 1).toNat < (m7.arr64 IW).size := by omega
    have hmk : rdW ((m7.set64 IW (r4.headD 0 + 1) 0).arr64 IW) (r4.headD 0 + 1) = 0 := by
      rw [rdW_set64, ite_eq_left ⟨rfl, rfl, hin⟩]
    have hL8 : q = 0 → Lim0 (m7.set64 IW (r4.headD 0 + 1) 0) (rl.headD 0) := fun hq g hg => by
      rw [rdW_set64]
      split
      · rfl
      · exact hL7 hq g hg
    have hI8 : IWOK (m7.set64 IW (r4.headD 0 + 1) 0) := iwok_frame (hf57.trans hf78) hA5.ok
    have hsz : ((m7.set64 IW (r4.headD 0 + 1) 0).arr64 IW).size = (m7.arr64 IW).size := hf78.size IW
    generalize m7.set64 IW (r4.headD 0 + 1) 0 = m8 at hf78 hmk hL8 hI8 hsz ⊢
    have hf38 : MemFrame [IW] [200] m3 m8 :=
      hf35.trans ((hf57.trans hf78).mono (by simp) (by simp))
    have hf18 : MemFrame [IW, HNIX] [75, 76, 200] m1 m8 :=
      (hf13.mono (by simp) (by simp)).trans (hf38.mono (by simp) (by simp))
    have hE : SorryEnv m8 a ds (r1.headD 0) (r4.headD 0) := by
      obtain ⟨s, hs⟩ := hseen
      refine ⟨ArenaR.frame_ext _ _ (by decide) (by simp) m1 m8 hf18 a hA,
        ⟨s, memoRG_frame hsSch hsSch_wf bmKey _ _ _ (by decide) (by decide) m1 m8 hf18 _ hs⟩,
        memoRV_frame hnSch hnSch_wf nmKey _ [IW] [200] (by decide) (by decide) m3 m8 hf38
          (fun _ _ h => h) _ hR3, hmk, by omega, ?_⟩
      rw [hf18.arr DECL (by decide) (by decide), hf18.arr DLP (by decide) (by decide)]
      exact hD
    rw [hf18.arr DECL (by decide) (by decide)]
    have hgo := uSorryGo_ref p hp hh (lm := rl.headD 0) (tg := r4.headD 0) (ws := r5.headD 0)
      hsa hN hN59 n m8 0 hE (by simp) (by simp)
    have hfirst : ∀ x, (firstUndeclaredSorryGo IDeclaration.usedConsts (decI (r1.headD 0))
        (ds.toList.drop (0 : Word).toNat) (0 : Word).toNat).run a = .ok (x, a) →
        (firstUndeclaredSorry IDeclaration.usedConsts ds).run a = .ok (x, a) := fun x h => by
      rw [firstUndeclaredSorry, StateT.run_bind, hpin', except_ok_bind]
      simpa using h
    have hat : ∀ i, SorryAt a ds (decI (r1.headD 0)) i →
        (undeclaredAt IDeclaration.usedConsts ds i).run a = .ok (true, a) := by
      rintro i ⟨d, hd, hu, hno⟩
      simp only [undeclaredAt, hd, StateT.run_bind, hpin', except_ok_bind, hu, ite_true, hno]
      rfl
    rcases c7 : callE p n "undeclared_sorry_go"
        [r1.headD 0, rdW (m1.arr64 DECL) 0, rl.headD 0, r4.headD 0, r5.headD 0, 0] m8
      with e | ⟨r7, m9⟩
    · simp only [uSorryE.k_undeclared_sorry_go]
      intro hG hk
      obtain ⟨h1, ⟨i, hi⟩, h2⟩ := RefC.run_err
        (undeclaredSorryGo_specE p hp n ⟨m8, Locals.init []⟩ _ _ _ _ _ _)
        (fun e he h => absurd he h) hG trivial hgo c7 hk
      exact ⟨h1, ⟨i, hat i hi⟩, fun hq => (h2 (hL8 hq)).imp fun i hi => hfirst _ hi⟩
    · simp only [uSorryE.k_undeclared_sorry_go]
      obtain ⟨s7, hs7, -, h2, h3, h1⟩ := RefC.run_ok
        (undeclaredSorryGo_specE p hp n ⟨m8, Locals.init []⟩ _ _ _ _ _ _) hgo c7
      simp only at h1 h2 h3
      rw [hs7] at h2 h3
      exact ⟨(hf18.mono (by simp) (by simp)).trans (h2.mono (by simp) (by simp)), h3,
        ⟨_, memoRV_frame hnSch hnSch_wf nmKey _ [HSEEN] [73, 74] (by decide) (by decide) m8 m9 h2
          (fun _ _ h => h) _ hE.nix⟩,
        IWOK.frameC h2 (by decide) (by decide) (by decide) (by decide) (by decide) hI8,
        fun hq => hfirst _ (h1 (hL8 hq))⟩
  simp only [liftE_some, uSorryE.k_hoist_zero]
  split
  case isFalse => exact hj m6 hf6 fun _ => hL6
  rename_i hq
  rcases c8 : callW p n "sorry_lines" [r1.headD 0, rl.headD 0, 0, rdW (m6.arr64 CTL) 72] m6
    with _ | ⟨r8, m8⟩
  · simp only [liftE_none, uSorryE.k_sorry_lines]; exact z0
  obtain ⟨s8, hs8, -, hW8⟩ := triple_of_callW (s₀ := ⟨m6, Locals.init []⟩)
    (sorryLines_spec p hp n _ _ _ _ _) c8
  rw [hs8] at hW8
  have hf8 : MemFrame [IW] [] m5 m8 := hf6.trans (sLines_frame _ _ _ _ _ _ _ _ hW8)
  simp only [liftE_some, uSorryE.k_sorry_lines]
  split
  case isFalse => exact hj m8 hf8 fun h => absurd h hq.1
  -- no `sorryAx` constant at all
  have hf38 : MemFrame [IW] [200] m3 m8 := hf35.trans (hf8.mono (by simp) (by simp))
  have hf18 : MemFrame [IW, HNIX] [75, 76, 200] m1 m8 :=
    (hf13.mono (by simp) (by simp)).trans (hf38.mono (by simp) (by simp))
  obtain ⟨s, hs⟩ := hseen
  exact ⟨hf18.mono (by simp) (by simp),
    ⟨s, memoRG_frame hsSch hsSch_wf bmKey _ _ _ (by decide) (by decide) m1 m8 hf18 _ hs⟩,
    ⟨_, memoRV_frame hnSch hnSch_wf nmKey _ [IW] [200] (by decide) (by decide) m3 m8 hf38
      (fun _ _ h => h) _ hR3⟩, iwok_frame hf8 hA5.ok, fun h => absurd h hq.1⟩

end L.Checker
