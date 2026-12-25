module

public import ConAgua.Checker.SorryUseRef
public import ConAgua.Checker.PipeFinal
import ConAgua.Checker.PrepProgExt
import ConAgua.Checker.PrepProgHoist
import ConAgua.Checker.NoVerdictClosed
import ConAgua.Arena.IWFrame
import ConAgua.Checker.RomProgInit
import ConAgua.Front.FrontRunRef

@[expose] public section

/-!
# The stage `undeclared_sorry` at the checker's program

`undeclared_sorry(q)` runs after each `prepare_prelude`. From memory where `DECL` holds the prepared
records (`SorryPre`) a return keeps the arena, the pins, the records and the hoist's memos, and at
`q = 0` the twin's `firstUndeclaredSorry` found nothing (`undeclSorry_ok`); a reject is a record that
uses a `sorryAx` no earlier one declares (`undeclSorry_err`). So the relation after the preparation
(`R6`) holds after it too (`R6.undecl`).
-/

namespace L.Checker

open L L.Arena L.Front L.Rom ConAgua.Final
open ConRon.Arena ConRon.Arena.Frontend
open Std.WP
open scoped Lean.Order

set_option Elab.async false in
set_option maxRecDepth 100000 in
theorem checkerProg_sorryProg : SorryProg checkerProg := by
  unfold SorryProg sorryProg
  repeat (first | exact ProgHas.nil | refine ProgHas.cons rfl ?_)

/-- The word arrays `undeclared_sorry` writes. -/
abbrev sorryA : List TieredArray := [L.Ind.IW, HSEEN, HNIX]

/-- The control words `undeclared_sorry` writes. -/
abbrev sorryC : List Word := [73, 74, 75, 76, 200]

/-- A list of control words has `sorryC`'s, checked on the numbers (`decide` on words is slow). -/
theorem sorryC_sub {C : List Word}
    (h : ([73, 74, 75, 76, 200] : List Nat).all (fun n => (C.map UInt64.toNat).contains n) = true) :
    ∀ x ∈ sorryC, x ∈ C := by
  intro x hx
  have hn : x.toNat ∈ ([73, 74, 75, 76, 200] : List Nat) := by
    simp only [sorryC, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨y, hy, e⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp h _ hn))
  rwa [← UInt64.toNat_inj.mp e]

/-- What `undeclared_sorry` needs: the prepared records in `DECL`, the pins, the hoist's memos. -/
structure SorryPre (m : Mem) (a : AState) (ds : Array IDeclaration) : Prop where
  arena : ArenaR m a
  seen : ∃ s, SeenR m s
  nix : ∃ idx, NixR m idx
  iw : L.Ind.IWOK m
  pins : PinsR m a.pins
  recs : ∀ x (h : x < ds.size), DeclAtF (m.arr64 L.Front.DECL) (m.arr64 L.Front.DLP) x ds[x] ∧
    RecOK (m.arr64 L.Front.DECL) (m.arr64 L.Front.DLP) x
  cnt : (rdW (m.arr64 L.Front.DECL) 0).toNat = ds.size
  small : ds.size < 2 ^ 59

/-- What a return of `undeclared_sorry(q)` leaves. -/
structure SorryPost (m : Mem) (a : AState) (ds : Array IDeclaration) (q : Word) (m' : Mem) : Prop where
  frame : MemFrame sorryA sorryC m m'
  keep : L.Keep m m'
  seen : ∃ s, SeenR m' s
  nix : ∃ idx, NixR m' idx
  iw : L.Ind.IWOK m'
  none : q = 0 → firstUndeclaredSorry IDeclaration.usedConsts ds a = .ok (none, a)

/-- `undeclared_sorry(q)` returns, for any program that has its functions. -/
theorem undeclSorry_okP {p : Prog} (hp : SorryProg p) (hh : HoistProg p) (hx : HoistExt p)
    (n : Nat) (q : Word) (s₀ : St) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "undeclared_sorry" [q]
    ⦃fun _ s' => LocEq s' s₀ ∧
      ∀ a ds, SorryPre s₀.mem a ds → L.Keep s₀.mem s'.mem → SorryPost s₀.mem a ds q s'.mem; ⊤⦄ := by
  refine M.triple_of_run fun s r s' hs hr => ?_
  obtain ⟨hl, hx'⟩ := M.of_run' (P := fun s => s = s₀) hs hr (undeclaredSorry_specE p hp n s₀ q)
  refine ⟨hl, fun a ds h hk => ?_⟩
  have H := uSorry_ref p hp hh hx h.arena h.seen h.nix h.iw h.pins h.recs h.cnt h.small n q
  rw [hx'] at H
  obtain ⟨h1, h2, h3, h4, h5⟩ := H
  exact ⟨h1, hk, h2, h3, h4, h5⟩

/-- `undeclared_sorry(q)` fails, for any program that has its functions. -/
theorem undeclSorry_errP {p : Prog} (hp : SorryProg p) (hh : HoistProg p) (hx : HoistExt p)
    (hnv : closedNV p nvFns = true) {n : Nat} {q : Word} {s : St} {e : Err} {a : AState}
    {ds : Array IDeclaration} (h : SorryPre s.mem a ds)
    (hr : (invoke p (exec p n) "undeclared_sorry" [q]).run s = .error e) (hk : e.cls ≠ 0) :
    e.cls = 1 ∧ (∃ i, undeclaredAt IDeclaration.usedConsts ds i a = .ok (true, a)) ∧
      (q = 0 → ∃ i, firstUndeclaredSorry IDeclaration.usedConsts ds a = .ok (some i, a)) :=
  RefC.run_err (undeclaredSorry_specE p hp n ⟨s.mem, Locals.init []⟩ q)
    (fun _ h0 h => absurd h0 h) hnv hnv
    (uSorry_ref p hp hh hx h.arena h.seen h.nix h.iw h.pins h.recs h.cnt h.small n q)
    (L.Front.callE_of_run_err (s := s) hr) hk

/-- **`undeclared_sorry(q)` returns**. -/
theorem undeclSorry_ok (n : Nat) (q : Word) (s₀ : St) :
    ⦃fun s => s = s₀⦄ invoke checkerProg (exec checkerProg n) "undeclared_sorry" [q]
    ⦃fun _ s' => LocEq s' s₀ ∧
      ∀ a ds, SorryPre s₀.mem a ds → SorryPost s₀.mem a ds q s'.mem; ⊤⦄ :=
  triple_post (Triple.keep checkerProg_noSt8
      (undeclSorry_okP checkerProg_sorryProg checkerProg_hoistProg checkerProg_hoistExt n q s₀))
    fun _ _ ⟨⟨hl, hP⟩, hk, _⟩ => ⟨hl, fun a ds h => hP a ds h hk⟩

/-- **`undeclared_sorry(q)` fails** with a class other than `0`: a reject, of a record that uses a
`sorryAx` no earlier one declares. -/
theorem undeclSorry_err {n : Nat} {q : Word} {s : St} {e : Err} {a : AState}
    {ds : Array IDeclaration} (h : SorryPre s.mem a ds)
    (hr : (invoke checkerProg (exec checkerProg n) "undeclared_sorry" [q]).run s = .error e)
    (hk : e.cls ≠ 0) :
    e.cls = 1 ∧ (∃ i, undeclaredAt IDeclaration.usedConsts ds i a = .ok (true, a)) ∧
      (q = 0 → ∃ i, firstUndeclaredSorry IDeclaration.usedConsts ds a = .ok (some i, a)) :=
  undeclSorry_errP checkerProg_sorryProg checkerProg_hoistProg checkerProg_hoistExt checkerProg_nv
    h hr hk

/-! ## After the preparation -/

theorem R6.sorryPre {l m : Mem} {pb : ByteArray} {ds : Array IDeclaration} {a : AState}
    (h : R6 l m pb ds a) : SorryPre m a ds where
  arena := h.arena.base
  seen := h.seen
  nix := h.nix
  iw := h.iw
  pins := ⟨fun _ => h.pf.full⟩
  recs := fun x hx => ⟨h.decls.recs x hx, h.rok x hx⟩
  cnt := by simpa [rdW] using h.decls.count
  small := by
    have := h.decls.room
    have := ((CapsOK.keep h.since.keep h.since.caps).1 L.Front.DECL (by decide)).1
    omega

theorem sorryA_high : ∀ b ∈ sorryA, InHigh b ∧ 46 < b.arr := by
  intro b hb
  simp only [sorryA, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem sorryC_high : ∀ x ∈ sorryC, 64 ≤ x.toNat := by
  intro x hx
  simp only [sorryC, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A control word outside `sorryC`, by its number. -/
theorem not_mem_sorryC {x : Word} (h : x.toNat ∉ ([73, 74, 75, 76, 200] : List Nat)) : x ∉ sorryC := by
  intro hx
  simp only [sorryC, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact h (by decide)

/-- **The arena across the look.** -/
theorem arenaR_sorry {m m' : Mem} {a : AState} (h : ArenaR m a) (hf : MemFrame sorryA sorryC m m') :
    ArenaR m' a :=
  ArenaR.frame_ext sorryA sorryC (fun b hb => (sorryA_high b hb).1) sorryC_high m m' hf a h

set_option maxRecDepth 100000 in -- `decide` over the lists `preLoopA`, `preLoopC`
theorem preLoop_sorry : (∀ b ∈ sorryA, b ∈ preLoopA) ∧ ∀ x ∈ sorryC, x ∈ preLoopC :=
  ⟨by decide +kernel, sorryC_sub (by decide +kernel)⟩

/-- **The relation after the preparation holds after the look.** -/
theorem R6.undecl {l m m' : Mem} {pb : ByteArray} {ds : Array IDeclaration} {a : AState} {q : Word}
    (h : R6 l m pb ds a) (hp : SorryPost m a ds q m') : R6 l m' pb ds a := by
  have hf := hp.frame
  have hder : DerR m' a := DerR.frameM sorryA sorryC m m' hf
    (fun b hb => .inr (sorryA_high b hb).2) a h.arena.der
  refine
    { since := h.since.step hp.keep (hf.mono preLoop_sorry.1 preLoop_sorry.2)
      arena := ⟨arenaR_sorry h.arena.base hf, hder⟩
      decls := ?_
      pf := h.pf.frame hf (by decide) (by decide) (by decide) (not_mem_sorryC (by decide))
        (not_mem_sorryC (by decide)) (not_mem_sorryC (by decide))
      iw := hp.iw
      mode := h.mode.frame hf (not_mem_sorryC (by decide)) (not_mem_sorryC (by decide))
      c130 := by rw [hf.ctl 130 (not_mem_sorryC (by decide))]; exact h.c130
      seen := hp.seen
      nix := hp.nix
      rok := h.rok.frame hf (by decide) (by decide) }
  rw [hf.arr L.Front.DECL (by decide) (by decide), hf.arr L.Front.DLP (by decide) (by decide)]
  exact h.decls

/-- **The stage in entry 1**: `undeclared_sorry(1)` keeps the relation after the preparation. -/
theorem sorryStage_checker (b pb : ByteArray) (sz : TieredArray → Nat) :
    StageSpecA checkerProg "undeclared_sorry" [1] (Q6 b (checkerRels b pb sz))
      (Q6 b (checkerRels b pb sz)) := by
  intro n _ s₀
  refine triple_post (undeclSorry_ok n 1 s₀) fun _ s' ⟨hl, h⟩ => ⟨hl, ?_⟩
  rintro ⟨sA, pre, sB, rc, sC, ds, sD, hA, hB, hC, hD, h6⟩
  have h6 : R6 (loadMem b pb sz) s₀.mem pb ds sD := h6
  exact ⟨sA, pre, sB, rc, sC, ds, sD, hA, hB, hC, hD, h6.undecl (h _ _ h6.sorryPre)⟩

end L.Checker
