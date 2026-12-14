module

public import ConAgua.Front.FrontPreOK
public import ConAgua.Front.DriverRefine
public import ConAgua.Checker.FrontProg
import ConAgua.Verdict.FrontValidE
import ConAgua.Verdict.FrontQuotE
import ConAgua.Final.TwinVerdict
import all ConAgua.Front.Driver

@[expose] public section

/-!
# Bytes → stores, both outcomes: `front_run`

One unified model and one refinement (`docs/design/unifiede.md`). `front_run()` is `front_init()`
(lifted) and then `front_line(i)` from `i = 0` while `i` is inside the input, as con-ron's
`parseBytes` (and the streaming `parseChunks [b]`) runs `feedChunk` over the buffer and
`applyFinalLine` on its tail (`finishFrom`, `DriverRefine.lean`; the flag `fin` says how the tail is
read, and every theorem here holds for both). The loop reads `front_line` through its run (`RefC.run_ok`/`RefC.run_err` of
`frontLine_ref`): the next line needs the input bytes kept, a fact of the run (`Keep`).

`loop_ref` is one induction on the fuel, under the driver's invariant after the prelude's records
`D` (`FrontInvOK`; the stream's blank start is `D = #[]`): a `0` result is `finishFrom`'s
acceptance with the invariant after, a failure of class `≠ 0` claims that `finishFrom` fails with
that class (`ErrClaimV`): the lines before ran ok (`finishFrom_next`), the failing one is
`front_line`'s claim (`finishFrom_fail`). `frontRun_ref` adds `front_init` and `StateD.init`.
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConLeche.Frontend hiding StateD RecordVerdict applyLine parseBytes ParseResultD parseChunks
  feedChunk applyFinalLine processLineCoreD
open ConRon.Arena ConRon.Arena.Frontend

set_option experimental.vcgen true

namespace L.Front

/-- **`front_run`'s unified model**: `front_init` (outside the verdict closure) lifted, `front_line`
through its run. -/
l_model frontRun_specE (p : Prog) (hf : p.lookup "front_run" = some frontRun)
  fns [hf ↦ frontRunE]
  specs [callW_spec p n "front_init"]
  grind [arena_grind] unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## A failing line ends the twin's parse -/

/-- **A line whose `applyLine` fails or gives a verdict of class `c` ends `finishFrom` so**
(through `feedChunk`, or `applyFinalLine` for a last line without a newline). -/
theorem finishFrom_fail (fin : Bool) (st : StateD) (b : ByteArray) (i : USize) (lineNo : Nat) (a : AState)
    (r : LineRec) (q : USize) (hi : i < b.usize) (hb : b.size < USize.size) (hs : scanLineFwd b i = .ok r q)
    (hp : lineRecPlaced (lineNo == 0) r = true) (c : Word)
    (h : (∃ ce, (applyRecord st r).run a = .error ce ∧ twinCls ce = c) ∨
      ∃ v a', (applyRecord st r).run a = .ok (.inr v, a') ∧ twinCls v.toError = c) :
    TwinFailsV (finishFrom fin st b i lineNo) a c := by
  have hi' : i < USize.ofNat b.size := hi
  by_cases hq : q = 0
  · subst hq
    rcases h with ⟨ce, hce, hc⟩ | ⟨v, a', hv, hc⟩
    · refine .inl ⟨ce, ?_, hc⟩
      unfold finishFrom
      rw [feedChunk, dite_eq_left hi]
      simp [hs, hi', finalLine_ok fin st b i lineNo r hb hs, applyFinalLine, applyLine, hp, StateT.run_bind,
        hce]
      rfl
    · refine .inr ⟨v.toError, lineNo + 1, a', ?_, hc⟩
      unfold finishFrom
      rw [feedChunk, dite_eq_left hi]
      simp [hs, hi', finalLine_ok fin st b i lineNo r hb hs, applyFinalLine, applyLine, hp, StateT.run_bind,
        hv]
      rfl
  · rcases h with ⟨ce, hce, hc⟩ | ⟨v, a', hv, hc⟩
    · refine .inl ⟨ce, ?_, hc⟩
      unfold finishFrom
      rw [feedChunk, dite_eq_left hi]
      simp [hs, hq, applyLine, hp, StateT.run_bind, hce]
      rfl
    · refine .inr ⟨v.toError, lineNo + 1, a', ?_, hc⟩
      unfold finishFrom
      rw [feedChunk, dite_eq_left hi]
      simp [hs, hq, applyLine, hp, StateT.run_bind, hv]
      rfl

/-- **A line that stands where it may not ends the twin's parse with a reject** (`applyLine`'s
`.invalid`, con-leche task #673). -/
theorem finishFrom_misplaced (fin : Bool) (st : StateD) (b : ByteArray) (i : USize) (lineNo : Nat)
    (a : AState) (r : LineRec) (q : USize) (hi : i < b.usize) (hb : b.size < USize.size)
    (hs : scanLineFwd b i = .ok r q) (hp : lineRecPlaced (lineNo == 0) r = false) :
    TwinFailsV (finishFrom fin st b i lineNo) a 1 := by
  have hi' : i < USize.ofNat b.size := hi
  refine .inl ⟨.invalid (lineRecMisplaced r), ?_, rfl⟩
  by_cases hq : q = 0
  · subst hq
    unfold finishFrom
    rw [feedChunk, dite_eq_left hi]
    simp [hs, hi', finalLine_ok fin st b i lineNo r hb hs, applyFinalLine, applyLine, hp, StateT.run_bind]
    rfl
  · unfold finishFrom
    rw [feedChunk, dite_eq_left hi]
    simp [hs, hq, applyLine, hp, StateT.run_bind]
    rfl

/-- **Every scan failure is a reject** (con-leche tasks #673, #674: `scanErrToError` is `.invalid`
for every tag). -/
theorem twinCls_scanErrToError (e : ConLeche.Frontend.ScanErr) : twinCls (scanErrToError e) = 1 :=
  rfl

/-- **A line that does not scan ends the twin's parse with a reject**: through `feedChunk` when a
newline follows it, else through `applyFinalLine` on the tail, read in place or from a copy, which
fails as well (`ChunkBridge.scanLineFwd_extract_err`). -/
theorem finishFrom_scanErr (fin : Bool) (st : StateD) (b : ByteArray) (i : USize) (lineNo : Nat)
    (a : AState) (hi : i < b.usize) (hu : b.size < USize.size) (e : ScanErr)
    (hs : scanLineFwd b i = .err e) :
    TwinFailsV (finishFrom fin st b i lineNo) a 1 := by
  have hi' : i < USize.ofNat b.size := hi
  by_cases hn : newlineFrom b i = true
  · refine .inr ⟨_, lineNo + 1, a, ?_, twinCls_scanErrToError ⟨e.offset - i.toNat, e.what⟩⟩
    unfold finishFrom
    rw [feedChunk, dite_eq_left hi]
    simp [hs, hn]; rfl
  · have hn' : newlineFrom b i = false := by simpa using hn
    cases fin with
    | false =>
      refine .inr ⟨_, lineNo + 1, a, ?_, twinCls_scanErrToError ⟨e.offset - i.toNat, e.what⟩⟩
      unfold finishFrom
      rw [feedChunk, dite_eq_left hi]
      simp [hs, hn', hi', finalLine, applyFinalLine]; rfl
    | true =>
      obtain ⟨e', he'⟩ := ConAgua.Front.ChunkBridge.scanLineFwd_extract_err b i hu e hs
      refine .inr ⟨_, lineNo + 1, a, ?_, twinCls_scanErrToError ⟨e'.offset - (0 : USize).toNat, e'.what⟩⟩
      unfold finishFrom
      rw [feedChunk, dite_eq_left hi]
      simp [hs, hn', hi', finalLine, applyFinalLine, he']; rfl

/-- A claim at the prefixed parse state is one at the twin's own (`applyRecord_pre_run`). -/
theorem claimR_of_pre (D : Array IDeclaration) {st : StateD} {r : LineRec} {a : AState} {e : Err}
    (h : VerdictClaimR (applyRecord (st.pre D) r) a e) : VerdictClaimR (applyRecord st r) a e := by
  intro hk
  rcases h hk with ⟨ce, hce, hc⟩ | ⟨v, a', hv, hc⟩
  · refine .inl ⟨ce, ?_, hc⟩
    rw [applyRecord_pre_run] at hce
    cases hr : (applyRecord st r).run a with
    | error e' => rw [hr] at hce; cases hce; rfl
    | ok x => rw [hr] at hce; cases hce
  · rw [applyRecord_pre_run] at hv
    cases hr : (applyRecord st r).run a with
    | error e' => rw [hr] at hv; cases hv
    | ok x =>
      obtain ⟨y, a''⟩ := x
      rw [hr] at hv
      cases y with
      | inl s => exfalso; simp [preL, Except.map] at hv
      | inr w =>
        simp [preL, Except.map] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact .inr ⟨w, a'', rfl, hc⟩

theorem twinFailsV_of_run_eq {α β : Type} {T T' : AM (Except (ConRon.Arena.CheckError × α) β)}
    {a a' : AState} {c : Word} (h : T.run a = T'.run a') (h' : TwinFailsV T' a' c) : TwinFailsV T a c := by
  rcases h' with ⟨ce, hce, hc⟩ | ⟨ce, i, a'', hce, hc⟩
  · exact .inl ⟨ce, h.trans hce, hc⟩
  · exact .inr ⟨ce, i, a'', h.trans hce, hc⟩

/-! ## One line keeps the invariant -/

/-- **A line con-ron applies keeps the driver's invariant**: `front_line`'s ok fact at the prefixed
parse state (`FrontLinePost`), the input kept, is the twin's step at its own parse state
(`applyRecord_pre_*`), with the bridge invariant (`TwinOK.line`), the records' words
(`recOK_line`) and the twin's records (`applyLine_decls`) after. -/
theorem lineStep_ok (D : Array IDeclaration) (b : ByteArray) {m m' : Mem} {i : USize} {nx : Word}
    {st : StateD} {a : AState} {lineNo : Nat} (hI : FrontInvOK D b m a st)
    (hk : m'.arr8 IN = m.arr8 IN) (hS : LineStep b i (lineNo == 0) nx (st.pre D) a m') (hg : DGrow m m') (hmo : ModeOK m') :
    LineStepI (FrontInvOK D b) b i lineNo nx st a m' := by
  obtain ⟨r', q, st₁, h1, h2, hpl, h3, h4, h5, h6⟩ := hS
  have h3' := (applyRecord_pre_ok D).mp h3
  rw [applyRecord_pre_res D h3'] at h4
  rw [applyRecord_pre_st D] at h5
  cases hres : AM.res (applyRecord st r') a with
  | inr v => rw [hres] at h4; cases h4
  | inl st₀ =>
  rw [hres] at h4
  simp only [preL, Sum.map_inl, Sum.inl.injEq] at h4
  subst h4
  have hInv : FrontInvP D b m' (AM.st (applyRecord st r') a) st₀ :=
    ⟨hk.trans hI.1.1, h5, h6, hI.1.2.2.2.1.line h3' hres, hmo⟩
  have hrun := AM.run_of_ok _ _ h3'
  rw [hres] at hrun
  have hd := applyLine_decls hrun
  refine ⟨r', q, st₀, h1, h2, hpl, h3', hres, hInv, recOK_line hI.1.2.2.1 hInv.2.2.1 hg hI.2.1 hd, ?_⟩
  rcases hd with e | ⟨d, e, hgd⟩
  · rw [e]; exact hI.2.2
  · rw [e]
    intro d' hd'
    rcases Array.mem_push.mp hd' with h' | h'
    · exact hI.2.2 d' h'
    · rw [h']; exact hgd

/-! ## The driver -/

/-- What the driver's error arms assume: the lifted callees' closure and the scanner's `safety`
and quotient-kind converses on the input (the twin's name reads, `XV`, come from the invariant: `xOfTwin`). -/
structure FrontRunG (p : Prog) (b : ByteArray) : Prop where
  nv : closedNV p _root_.L.Checker.nvFns = true
  safe : SafeLink b
  quot : QuotLink b

section loop
variable {p : Prog} (hP : LineLookups p) (D : Array IDeclaration) (b : ByteArray)
  (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63)
include hP h64 hsize

/-- **The driver's loop, both outcomes**: from position `i` under the invariant, a `0` result is
`finishFrom`'s acceptance with the invariant after; a failure of class `≠ 0` ends `finishFrom`
with that class. -/
theorem loop_ref (fin : Bool) (K : Mem → Prop) (hK : ∀ m m', K m → DGrow m m' → K m') :
    ∀ (n : Nat) (i : USize) (m : Mem) (ln : Word) (st : StateD) (a : AState)
    (lineNo : Nat), FrontInvOK D b m a st → K m → ln.toNat ≤ i.toNat → ln.toNat = lineNo →
    RefC (FrontRunG p b) (frontRunE.loop1 p n m i.toUInt64 ln)
      (fun x => x.1 = 0 → ∃ st' a', (finishFrom fin st b i lineNo).run a = .ok (.ok (.ofState st'), a') ∧
        FrontInvOK D b x.2 a' st' ∧ K x.2)
      (ErrClaimV (finishFrom fin st b i lineNo) a) := by
  intro n
  induction n with
  | zero =>
    intro i m ln st a lineNo _ _ _ _
    simp only [frontRunE.loop1]
    exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
  intro i m ln st a lineNo hI hKm hln hlnN
  have hm : m.arr8 IN = b.data := hI.1.1
  have hsz : m.len8 IN0 = UInt64.ofNat b.data.size := by
    show UInt64.ofNat (m.arr8 IN).size = _; rw [hm]
  by_cases hlt : i.toUInt64 < m.len8 IN0
  rotate_left
  · rw [frontRunE.loop1.arm3 _ _ _ _ _ hlt]
    intro _
    refine ⟨st, a, finishFrom_end fin st b i lineNo a fun hi => hlt ?_, hI, hKm⟩
    rw [hsz]; exact (ConAgua.Scan.RecordsLink.lt_usize_iff b h64 hsize i).mp hi
  obtain ⟨f, hj, hf⟩ : ∃ f, frontRunE.loop1 p (n + 1) m i.toUInt64 ln = frontRunE.j1 p n i.toUInt64 ln f m ∧
      (f != 0) = (lineNo == 0) := by
    by_cases h0 : ln = 0
    · subst h0; subst hlnN; exact ⟨1, frontRunE.loop1.arm1 _ _ _ _ _ hlt rfl, by decide⟩
    · refine ⟨0, frontRunE.loop1.arm2 _ _ _ _ _ hlt h0, ?_⟩
      subst hlnN
      have : ln.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by simpa using h))
      simpa using this
  rw [hj, frontRunE.j1.eq_1]
  rw [hsz] at hlt
  have hi : i < b.usize := (ConAgua.Scan.RecordsLink.lt_usize_iff b h64 hsize i).mpr hlt
  have hin := ConLeche.Frontend.usizeInBounds b i hi
  have hu : b.size < USize.size := by
    rw [show USize.size = 2 ^ 64 by simp [USize.size, h64]]; omega
  have hiN : i.toNat ≤ b.size := by omega
  have hln1 : (ln + 1) ≠ 0 := by
    intro h0
    have := congrArg UInt64.toNat h0
    rw [UInt64.toNat_add] at this
    simp at this
    have := ln.toNat_lt; omega
  have hR := frontLine_ref hP h64 hsize n hm hI.1.2.1 hI.1.2.2.1 hI.1.2.2.2.1.1 hI.1.2.2.2.2 i hiN f
  have hs := frontLine_specE p hP.front_line hP.apply_dline hP.apply_ind hP.apply.decl.apply_decl
    hP.apply.decl.decl_kind hP.apply.decl.expr hP.apply_nstr hP.apply_nnum hP.apply_level
    hP.apply_str hP.apply_rec n ⟨m, Locals.init []⟩ i.toUInt64 f
  rcases h1 : callE p n "front_line" [i.toUInt64, f] m with e1 | ⟨r1, m1⟩
  · rw [frontRunE.k_front_line.none]
    intro hG hk
    obtain ⟨r, q, hsc, ⟨hpl, hc⟩ | ⟨hpl, hc1⟩⟩ := RefC.run_err hs (fun e h0 h => absurd h0 h) hG.nv
      ⟨⟨hG.nv, L.Front.Ind.xOfTwin D a st hI.1.2.2.2.1⟩, hG.safe, hG.quot⟩ hR h1 hk
    · exact finishFrom_fail fin st b i lineNo a r q hi hu hsc (hf ▸ hpl) e1.cls (claimR_of_pre D hc hk)
    · rw [hc1]; exact finishFrom_misplaced fin st b i lineNo a r q hi hu hsc (hf ▸ hpl)
  obtain ⟨s1, hs1, -, hpost⟩ := RefC.run_ok hs hR h1
  obtain ⟨sk, hsk, hkp⟩ := triple_of_callE (Triple.keep hP.apply.decl.expr.no_st8
    (M.triple_of_run (P := fun s => s = ⟨m, Locals.init []⟩) (Q := fun _ _ => True)
      fun _ _ _ _ _ => trivial)) h1
  have hkeep : m1.arr8 IN = m.arr8 IN := by rw [← hsk]; exact hkp.2.1.arr8 IN
  rw [hs1] at hpost
  rcases hpost.res with ⟨h0, e, hse⟩ | ⟨nx, hr, hS⟩ | ⟨c, hr, e, hse⟩
  · -- a line that does not scan: the twin rejects (`scanErrToError`)
    rw [frontRunE.k_front_line.abort1 _ _ _ _ _ _ (by rw [show r1 = [0, 0] from h0]; rfl)]
    exact fun _ _ => finishFrom_scanErr fin st b i lineNo a hi hu e hse
  rotate_left
  · -- a string that is no `String`, a byte array literal that is no hexadecimal pairs: the twin
    -- rejects (`scanErrToError`)
    obtain rfl : r1 = [2, c] := hr
    have h0 : ([2, c] : List Word).headD 0 ≠ 0 := by simp
    have h2 : ([2, c] : List Word).headD 0 = 2 := rfl
    have hT := finishFrom_scanErr fin st b i lineNo a hi hu e hse
    by_cases hc1 : c = 18446744073709551615
    · rw [frontRunE.k_front_line.abort2 _ _ _ _ _ _ h0 h2 hc1]
      exact fun _ _ => hT
    by_cases hc2 : c = 18446744073709551614
    · rw [frontRunE.k_front_line.abort3 _ _ _ _ _ _ h0 h2 hc1 hc2]
      exact fun _ _ => hT
    · rw [frontRunE.k_front_line.abort4 _ _ _ _ _ _ h0 h2 hc1 hc2]
      exact fun _ _ => hT
  rw [hf] at hS
  obtain ⟨r, q, st', hsc, hq, hpl, hok', hres, hInv⟩ :=
    lineStep_ok D b hI hkeep hS hpost.grow hpost.mode
  have hrun := AM.run_of_ok _ _ hok'
  rw [hres] at hrun
  obtain rfl : r1 = [1, nx] := hr
  have h0 : ([1, nx] : List Word).headD 0 ≠ 0 := by simp
  have h2 : ([1, nx] : List Word).headD 0 ≠ 2 := by simp
  by_cases hnx : nx = 0
  · rw [frontRunE.k_front_line.arm1 _ _ _ _ _ _ h0 h2 hnx]
    intro _
    have hq0 : q = 0 := by
      apply USize.toNat_inj.mp
      have := congrArg UInt64.toNat (hq.trans hnx)
      simpa [USize.toNat_toUInt64] using this
    subst hq0
    exact ⟨st', _, finishFrom_last fin st b i lineNo a r st' _ hi hu hsc hpl hrun, hInv, hK _ _ hKm hpost.grow⟩
  by_cases hle : nx ≤ i.toUInt64
  · rw [frontRunE.k_front_line.arm2 _ _ _ _ _ _ h0 h2 hnx hle]
    exact fun h => absurd h hln1
  rw [frontRunE.k_front_line.arm3 _ _ _ _ _ _ h0 h2 hnx hle]
  have hq0 : q ≠ 0 := by intro h0'; apply hnx; rw [← hq, h0']; rfl
  have hiq : i < q := by rw [ConAgua.Scan.lt_toUInt64_iff, hq]; exact UInt64.not_le.mp hle
  have hnext := finishFrom_next fin st b i lineNo a r q st' _ hi hsc hq0 hiq hpl hrun
  have hqi := USize.lt_iff_toNat_lt.mp hiq
  have hR' := ih q m1 (ln + 1) st' _ (lineNo + 1) hInv (hK _ _ hKm hpost.grow) (by rw [UInt64.toNat_add]; simp; omega)
    (by rw [UInt64.toNat_add]; simp; omega)
  simp only [List.tail_cons, List.headD_cons]
  rw [← hq]
  refine RefC.mono hR' (fun x hx h0 => ?_) (fun e _ h hk => twinFailsV_of_run_eq hnext (h hk))
  obtain ⟨st'', a'', h1, h2⟩ := hx h0
  exact ⟨st'', a'', by rw [hnext]; exact h1, h2⟩

/-- **`front_run`, both outcomes, with a fact `K` of the memory that every line's growth keeps
(`DGrow`)**. -/
theorem frontRun_refK (fin : Bool) (K : Mem → Prop) (hK : ∀ m m', K m → DGrow m m' → K m')
    (hpi : p.lookup "front_init" = some frontInit) (n : Nat) {m : Mem}
    {a₀ : AState}
    (h₀ : m.arr8 IN = b.data ∧ ArenaD m a₀ ∧ StateDR m (StateD.blank.pre D) ∧
      ConRon.Bridge.StateOK a₀ ∧ a₀.store.scratchOn = false ∧ ConRon.Bridge.PinsOK a₀ ∧
      (∀ x < D.size, L.Checker.RecOK (m.arr64 DECL) (m.arr64 DLP) x) ∧ ModeOK m) (hKm : K m) :
    RefC (FrontRunG p b) (frontRunE p n m)
      (fun x => x.1 = 0 → ∃ st' a', (parseFin fin b).run a₀ = .ok (.ok (.ofState st'), a') ∧
        FrontInvOK D b x.2 a' st' ∧ K x.2)
      (ErrClaimV (parseFin fin b) a₀) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [frontRunE]
  rcases h1 : callW p n "front_init" [] m with _ | ⟨r1, m1⟩
  · rw [liftE_none, frontRunE.k_front_init.none]; exact fun _ hk => absurd (by simp) hk
  rw [liftE_some, frontRunE.k_front_init.arm1]
  obtain ⟨s1, rfl, hK1, -, -⟩ := triple_of_callW (frontInitK_spec p hP.apply.decl.expr.front
    hP.apply.decl.expr hpi n ⟨m, Locals.init []⟩) h1
  obtain ⟨st₀, a₁, hrun, hI⟩ := initKW_inv_ok D b m _ a₀ h₀ hK1
  have hu : parseFin fin b = (StateD.init >>= fun st => finishFrom fin st b 0 0) :=
    parseFin_eq fin b (by rw [show USize.size = 2 ^ 64 by simp [USize.size, h64]]; omega)
  have hR := loop_ref hP D b h64 hsize fin K hK (n + 1) 0 s1.mem 0 st₀ a₁ 0 hI
    (hK _ _ hKm (initKW_dk m s1.mem hK1).grow) (by simp) (by simp)
  refine RefC.mono hR (fun x hx h0 => ?_) (fun e _ h hk => ?_)
  · obtain ⟨st', a', h1, h2⟩ := hx h0
    exact ⟨st', a', by rw [hu, StateT.run_bind, hrun]; exact h1, h2⟩
  · rw [hu]; exact ConAgua.Final.TwinFailsV.bind_ok hrun (h hk)


/-- **`front_run`, both outcomes**: from a memory holding `b`, related to `a₀` and the blank parse
state after the prelude's records `D`, a `0` result is the twin's parse's acceptance (`parseFin fin b`:
`parseChunks [b]` or `parseBytes b`) with the
driver's invariant after; a failure of class `≠ 0` claims that the parse fails with that
class. -/
theorem frontRun_ref (fin : Bool) (hpi : p.lookup "front_init" = some frontInit) (n : Nat) {m : Mem}
    {a₀ : AState}
    (h₀ : m.arr8 IN = b.data ∧ ArenaD m a₀ ∧ StateDR m (StateD.blank.pre D) ∧
      ConRon.Bridge.StateOK a₀ ∧ a₀.store.scratchOn = false ∧ ConRon.Bridge.PinsOK a₀ ∧
      (∀ x < D.size, L.Checker.RecOK (m.arr64 DECL) (m.arr64 DLP) x) ∧ ModeOK m) :
    RefC (FrontRunG p b) (frontRunE p n m)
      (fun x => x.1 = 0 → ∃ st' a', (parseFin fin b).run a₀ = .ok (.ok (.ofState st'), a') ∧
        FrontInvOK D b x.2 a' st')
      (ErrClaimV (parseFin fin b) a₀) :=
  RefC.mono (frontRun_refK hP D b h64 hsize fin (fun _ => True) (fun _ _ _ _ => trivial) hpi n h₀ trivial)
    (fun x hx h0 => by obtain ⟨st', a', h1, h2, -⟩ := hx h0; exact ⟨st', a', h1, h2⟩)
    (fun _ _ h => h)

end loop

/-! ## The ok half as triples -/

theorem blank_pre_nil : StateD.blank.pre #[] = StateD.blank := by
  simp [StateD.pre, StateD.blank]

theorem pre_nil (st : StateD) : st.pre #[] = st := by
  cases st; simp [StateD.pre]

/-- **Bytes → stores**: when `front_run()` returns `0` on a memory holding the input `b` and
related to the arena state `a₀` (by `ArenaD`) and to the blank parse state, con-ron's
`parseBytes b` accepts from `a₀`, and the memory after is related to its final arena state by
`ArenaD` and to its final parse state by `StateDR` (`frontRun_ref`'s ok half, `D = #[]`). -/
@[refines ConRon.Arena.Frontend.parseBytes]
theorem frontRun_refines {p : Prog} (hP : LineLookups p) (hpi : p.lookup "front_init" = some frontInit)
    (hpd : p.lookup "front_run" = some frontRun) (b : ByteArray) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b.data) (a₀ : AState)
    (hA : ArenaD s₀.mem a₀) (hD : StateDR s₀.mem StateD.blank) (hok : ConRon.Bridge.StateOK a₀)
    (hoff : a₀.store.scratchOn = false) (hpins : ConRon.Bridge.PinsOK a₀) (hmode : ModeOK s₀.mem) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "front_run" []
    ⦃fun r s' => r.headD 0 = 0 → ∃ st' a', (parseBytes b).run a₀ = .ok (.ok (.ofState st'), a') ∧
      ArenaD s'.mem a' ∧ StateDR s'.mem st'; ⊤⦄ :=
  triple_post (RefC.triple (frontRun_specE p hpd n s₀) (frontRun_ref hP #[] b h64 hsize false hpi n
      ⟨hm, hA, by rw [blank_pre_nil]; exact hD, hok, hoff, hpins, fun x hx => absurd hx (by simp),
        hmode⟩)) fun _ _ ⟨_, h⟩ h0 => by
    obtain ⟨st', a', h1, ⟨-, h2, h3, -⟩, -⟩ := h h0
    exact ⟨st', a', h1, h2, by rw [← pre_nil st']; exact h3⟩

/-- **Bytes → stores at the checker's program, after the prelude's records `D`**: when `front_run()`
returns `0`, con-ron's parse `parseFin fin b` accepts, the memory after is related to the arena state and
the twin's parse state prefixed by `D`, and every record is `RecOK` (`frontRun_ref`'s ok half,
through `checkerProg_front_run`). -/
theorem frontRunOK_checker (fin : Bool) (D : Array IDeclaration) (b : ByteArray)
    (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63) (n : Nat) (s₀ : St)
    (hm : s₀.mem.arr8 IN = b.data) (a₀ : AState) (hA : ArenaD s₀.mem a₀)
    (hD : StateDR s₀.mem (StateD.blank.pre D)) (hok : ConRon.Bridge.StateOK a₀)
    (hoff : a₀.store.scratchOn = false) (hpins : ConRon.Bridge.PinsOK a₀)
    (hR : ∀ x < D.size, L.Checker.RecOK (s₀.mem.arr64 DECL) (s₀.mem.arr64 DLP) x)
    (hmode : ModeOK s₀.mem) :
    ⦃fun s => s = s₀⦄
    invoke L.Checker.checkerProg (exec L.Checker.checkerProg n) "front_run" []
    ⦃fun r s' => r.headD 0 = 0 → ∃ st' a', (parseFin fin b).run a₀ = .ok (.ok (.ofState st'), a') ∧
      ArenaD s'.mem a' ∧ StateDR s'.mem (st'.pre D) ∧ TwinOK a' st' ∧ ModeOK s'.mem ∧
      (∀ x < D.size + st'.decls.size, L.Checker.RecOK (s'.mem.arr64 DECL) (s'.mem.arr64 DLP) x); ⊤⦄ := by
  rw [L.Checker.checkerProg_front_run n]
  exact triple_post (RefC.triple (frontRun_specE frontAllProg rfl n s₀)
      (frontRun_ref frontAllProg_line D b h64 hsize fin rfl n
        ⟨hm, hA, hD, hok, hoff, hpins, hR, hmode⟩)) fun _ _ ⟨_, h⟩ h0 => by
    obtain ⟨st', a', h1, ⟨-, h2, h3, h4, hM⟩, h5, -⟩ := h h0
    exact ⟨st', a', h1, h2, h3, h4, hM, h5⟩

/-- **`frontRunOK_checker` with a fact `K` of the memory that every line's growth keeps** (`DGrow`:
the records and the pool's words up to its top stay, the top does not move down). -/
theorem frontRunOKK_checker (fin : Bool) (K : Mem → Prop) (hK : ∀ m m', K m → DGrow m m' → K m')
    (D : Array IDeclaration) (b : ByteArray)
    (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63) (n : Nat) (s₀ : St)
    (hm : s₀.mem.arr8 IN = b.data) (a₀ : AState) (hA : ArenaD s₀.mem a₀)
    (hD : StateDR s₀.mem (StateD.blank.pre D)) (hok : ConRon.Bridge.StateOK a₀)
    (hoff : a₀.store.scratchOn = false) (hpins : ConRon.Bridge.PinsOK a₀)
    (hR : ∀ x < D.size, L.Checker.RecOK (s₀.mem.arr64 DECL) (s₀.mem.arr64 DLP) x)
    (hmode : ModeOK s₀.mem) (hKm : K s₀.mem) :
    ⦃fun s => s = s₀⦄
    invoke L.Checker.checkerProg (exec L.Checker.checkerProg n) "front_run" []
    ⦃fun r s' => r.headD 0 = 0 → ∃ st' a', (parseFin fin b).run a₀ = .ok (.ok (.ofState st'), a') ∧
      ArenaD s'.mem a' ∧ StateDR s'.mem (st'.pre D) ∧ TwinOK a' st' ∧ ModeOK s'.mem ∧
      (∀ x < D.size + st'.decls.size, L.Checker.RecOK (s'.mem.arr64 DECL) (s'.mem.arr64 DLP) x) ∧
      K s'.mem; ⊤⦄ := by
  rw [L.Checker.checkerProg_front_run n]
  exact triple_post (RefC.triple (frontRun_specE frontAllProg rfl n s₀)
      (frontRun_refK frontAllProg_line D b h64 hsize fin K hK rfl n
        ⟨hm, hA, hD, hok, hoff, hpins, hR, hmode⟩ hKm)) fun _ _ ⟨_, h⟩ h0 => by
    obtain ⟨st', a', h1, ⟨⟨-, h2, h3, h4, hM⟩, h5, -⟩, hk⟩ := h h0
    exact ⟨st', a', h1, h2, h3, h4, hM, h5, hk⟩

/-- **`front_run` of the checker's program refines the twin's streaming parse of one chunk**
(`parseChunks [b]`, the checker statement's form; `parseFin true`). -/
@[refines ConRon.Arena.Frontend.parseChunks]
theorem frontRun_checker_chunks (b : ByteArray) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b.data) (a₀ : AState)
    (hA : ArenaD s₀.mem a₀) (hD : StateDR s₀.mem StateD.blank) (hok : ConRon.Bridge.StateOK a₀)
    (hoff : a₀.store.scratchOn = false) (hpins : ConRon.Bridge.PinsOK a₀) (hmode : ModeOK s₀.mem) :
    ⦃fun s => s = s₀⦄
    invoke L.Checker.checkerProg (exec L.Checker.checkerProg n) "front_run" []
    ⦃fun r s' => r.headD 0 = 0 → ∃ st' a', (parseChunks [b]).run a₀ = .ok (.ok (.ofState st'), a') ∧
      ArenaD s'.mem a' ∧ StateDR s'.mem st'; ⊤⦄ := by
  exact triple_post (frontRunOK_checker true #[] b h64 hsize n s₀ hm a₀ hA (by rw [blank_pre_nil]; exact hD)
      hok hoff hpins (fun x hx => absurd hx (by simp)) hmode) fun _ _ h h0 => by
    obtain ⟨st', a', h1, h2, h3, -⟩ := h h0
    exact ⟨st', a', h1, h2, by rw [← pre_nil st']; exact h3⟩

/-- A call into the frontend runs in `frontAllProg` as in `checkerProg`. -/
theorem callE_frontAll {g : FnName} (hg : L.Checker.inFront g = true) (n : Nat) (args : List Word)
    (m : Mem) : callE frontAllProg n g args m = callE L.Checker.checkerProg n g args m := by
  unfold callE
  rw [L.Checker.invoke_exec_agree (P := L.Checker.inFront)
    (fun f hf => L.Checker.checkerProg_frontAgree f ((L.Checker.inFront_iff f).1 hf))
    L.Checker.checkerProg_frontClosed n hg]

/-- A failing run is a failing call (`callE`) from its memory. -/
theorem callE_of_run_err {p : Prog} {k : Nat} {f : FnName} {vs : List Word} {s : St} {e : Err}
    (h : (invoke p (exec p k) f vs).run s = .error e) : callE p k f vs s.mem = .error e := by
  rw [invoke_run_loc'] at h
  unfold callE
  cases hr : (invoke p (exec p k) f vs).run ⟨s.mem, Locals.init []⟩ with
  | error e' => rw [hr] at h; cases h; rfl
  | ok v => rw [hr] at h; cases h

/-- **`front_run` at the checker's program, the error half**: a failing call (class `≠ 0`) from
the driver's start claims that the parse `parseFin fin b` fails with that class. -/
theorem frontRun_errClaim (fin : Bool) (D : Array IDeclaration) (b : ByteArray)
    (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63) (hSL : SafeLink b) (n : Nat)
    (m : Mem) (a₀ : AState)
    (h₀ : m.arr8 IN = b.data ∧ ArenaD m a₀ ∧ StateDR m (StateD.blank.pre D) ∧
      ConRon.Bridge.StateOK a₀ ∧ a₀.store.scratchOn = false ∧ ConRon.Bridge.PinsOK a₀ ∧
      (∀ x < D.size, L.Checker.RecOK (m.arr64 DECL) (m.arr64 DLP) x) ∧ ModeOK m)
    {e : Err} (he : callE L.Checker.checkerProg n "front_run" [] m = .error e) :
    ErrClaimV (parseFin fin b) a₀ e :=
  RefC.run_err (frontRun_specE frontAllProg rfl n ⟨m, Locals.init []⟩) (fun _ h0 h => absurd h0 h)
    L.Front.Ind.frontAllProg_nv ⟨L.Front.Ind.frontAllProg_nv, hSL, quotLink h64 b hsize⟩
    (frontRun_ref frontAllProg_line D b h64 hsize fin rfl n h₀)
    (by rw [callE_frontAll (by decide) n [] m]; exact he)

end L.Front
