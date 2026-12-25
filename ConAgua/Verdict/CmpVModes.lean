module

public import ConAgua.Final.CompareTwinVerdict
public import ConAgua.Final.CmpRuns
import ConAgua.Verdict.FrontSafeE
import ConAgua.Checker.CheckARun
import ConAgua.Checker.NoVerdictClosed
import ConAgua.Checker.PreludeRef
import ConAgua.Checker.RomProgInit
import ConAgua.Front.FrontRunRef
import all ConAgua.Checker.Entry
import all ConAgua.Checker.CompareEntry
import all ConAgua.Arena.FreezeCmp
import all ConAgua.Checker.CmpSeqEntry
public import ConAgua.Checker.VerdictEntry1
import ConAgua.L.WordOff
public import ConAgua.Checker.CompareChain6Run

@[expose] public section

/-!
# The compared run's modes `4`, `5`, `6` fail only where the twin does (lane compare2, helper
compare2-verdict)

Mode `4` (`check_c1`) and mode `5` (`check_c2`) run the stages of entry 1: of their callees only
`builtin_prelude`, `front_run` and `undeclared_sorry` can fail with a class other than `0` (the others are in `nvFns`,
`checkerProg_nv`), and their error halves (`FrontStageE.lean`) claim the twin's prelude or parse
failing, the challenge's (`TwinCompareStagesFail.prelude`, `.frontC`) or the solution's (`.frontS`,
at `CmpAt4`'s twin prefix), or a use of an undeclared `sorryAx` in the solution (`.undeclS`). In modes
`6` and `7` (`check_c3`) only `undeclared_sorry` can, on the challenge's records (`.undeclC`).

* `cmpV_a4`: a failing mode-`4` run of class other than `0` is `TwinCompareStagesFail`;
* `cmpV_a5`: so is a failing mode-`5` run after mode `4` returned `2^63`;
* `cmpV_a67`: so is a failing mode-`6` or mode-`7` run after mode `5`'s index build.
-/

namespace L.Checker

open L L.Arena L.Front L.Rom L.Compiler ConAgua.Final
open ConRon.Arena ConRon.Arena.Frontend
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

/-! ## The stages' error specs at the compared run -/

/-- `builtin_prelude`'s error half, claiming the compared run's prelude failing. -/
theorem cmpV_preludeStageE (bC bS pb : ByteArray) (sz : TieredArray → Nat) (hin : InputsOK bC pb sz) :
    StageSpecE checkerProg "builtin_prelude" [] (Q3 bC (checkerRels bC pb sz))
      (TwinCompareStagesFail bC bS) := by
  intro n _hn s₀
  refine M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e hs hr hQ hk => ?_
  subst hs
  obtain ⟨sA, hA, h3⟩ := hQ
  have h3 : R3 (loadMem bC pb sz) s.mem pb sA := h3
  have hc := CapsOK.keep h3.since.keep h3.since.caps
  exact TwinCompareStagesFail.prelude hA (RefC.run_err (builtinPrelude_specE checkerProg checkerProg_builtin n
      ⟨s.mem, Locals.init []⟩) (fun _ h0 h => absurd h0 h) checkerProg_nv trivial
    (builtinPrelude_ref hin.1 sA n
      ⟨h3.arena, h3.sdr, h3.twin, Nat.lt_of_lt_of_le (by decide) hc.2.1, h3.mode, h3.pinsFull,
        (hc.1 L.Front.DECL (by decide)).1⟩)
    (L.Front.callE_of_run_err (s := s) hr) hk)

/-- `front_run`'s error half at the `R4` of the bytes `b`: the twin's parse of `[b]` from `sB`
fails at that class. -/
theorem cmpV_frontRunE {b pb : ByteArray} {sz : TieredArray → Nat} (h64 : System.Platform.numBits = 64)
    (hb : b.size < 2 ^ 63) {pre : PreludeIx} {sB : AState} {n : Nat} {s : St} {e : Err}
    (h4 : R4 (loadMem b pb sz) s.mem pb pre sB)
    (hr : (invoke checkerProg (exec checkerProg n) "front_run" []).run s = .error e) (hk : e.cls ≠ 0) :
    TwinFailsV (parseChunks [b]) sB e.cls := by
  have hm : s.mem.arr8 IN = b.data := by rw [h4.since.keep.arr8]; exact loadMem_in b pb sz
  have hf := frontRun_errClaim true pre.decls b h64 hb (safeLink h64 b hb) n s.mem sB
    ⟨hm, h4.arena, h4.sdr, h4.twin.ok, h4.twin.off, h4.twin.pins, h4.rok, h4.mode⟩
    (L.Front.callE_of_run_err hr) hk
  exact hf

/-- The challenge's `front_run`'s error half. -/
theorem cmpV_frontCStageE (bC bS pb : ByteArray) (sz : TieredArray → Nat) (hin : InputsOK bC pb sz) :
    StageSpecE checkerProg "front_run" [] (Q4 bC (checkerRels bC pb sz)) (TwinCompareStagesFail bC bS) := by
  intro n _hn s₀
  refine M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e hs hr hQ hk => ?_
  subst hs
  obtain ⟨sA, pre, sB, hA, hB, h4⟩ := hQ
  exact TwinCompareStagesFail.frontC hA hB (cmpV_frontRunE hin.1 hin.2.1 h4 hr hk)

/-- The solution's `front_run`'s error half, before it (`QS4`). -/
theorem cmpV_frontSStageE (bC bS pb : ByteArray) (sz : TieredArray → Nat)
    (h64 : System.Platform.numBits = 64) (hb : bS.size < 2 ^ 63) :
    StageSpecE checkerProg "front_run" [] (QS4 bC bS pb sz) (TwinCompareStagesFail bC bS) := by
  intro n _hn s₀
  refine M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e hs hr hQ hk => ?_
  subst hs
  obtain ⟨sA, pre, sB, rC, sC, ⟨hA, hB, hC⟩, h4, -⟩ := hQ
  exact TwinCompareStagesFail.frontS hA hB hC (cmpV_frontRunE h64 hb h4 hr hk)

/-- The solution's `undeclared_sorry`'s error half, after its preparation (`QS6`). -/
theorem cmpV_sorrySStageE (bC bS pb : ByteArray) (sz : TieredArray → Nat) :
    StageSpecE checkerProg "undeclared_sorry" [1] (QS6 bC bS pb sz) (TwinCompareStagesFail bC bS) := by
  intro n _hn s₀
  refine M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e hs hr hQ hk => ?_
  subst hs
  obtain ⟨sA, pre, sB, rC, sC, rS, sC', dsS, sD, ⟨⟨hA, hB, hC⟩, hCS, hD⟩, h6, -⟩ := hQ
  obtain ⟨h1, ⟨i, hi⟩, -⟩ := undeclSorry_err h6.sorryPre hr hk
  rw [h1]
  exact TwinCompareStagesFail.undeclS hA hB hC hCS hD hi

/-- The challenge's `undeclared_sorry`'s error half, after its preparation (`Q63`). -/
theorem cmpV_sorryCStageE {bC bS pb : ByteArray} {sz : TieredArray → Nat} {PS : PhaseS bC bS} {m₇ m : Mem}
    (hF : FoldOn bS pb sz PS.dsS PS.ipins PS.sE PS.IS PS.sF m₇ m) (hst : Stash m PS.pre PS.rC)
    (hk6 : Keep6 m PS.pre) :
    StageSpecE checkerProg "undeclared_sorry" [0] (Q63 PS m) (TwinCompareStagesFail bC bS) := by
  intro n _hn s₀
  refine M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e hs hr hQ hk => ?_
  subst hs
  obtain ⟨m2, dsC, sG, h62, hP⟩ := hQ
  obtain ⟨h1, -, h0⟩ := undeclSorry_err (hP.sorryPre (hP.small hF hst hk6 h62)) hr hk
  obtain ⟨i, hi⟩ := h0 rfl
  obtain ⟨⟨hA, hB, hC⟩, hCS, hD⟩ := PS.pfx
  rw [h1]
  exact TwinCompareStagesFail.undeclC hA hB hC hCS hD PS.pinsR PS.idx hP.run hi

/-! ## The entries' errors from their stages -/

/-- **`check_c1()`'s error from its stages.** -/
theorem checkC1_err_of_stages {p : Prog} (hp : p.lookup "check_c1" = some checkC1L)
    {fs : List FnName} (hnv : closedNV p fs = true)
    (hm1 : "cap_check" ∈ fs) (hm2 : "pb_check" ∈ fs) (hm2p : "presize_tables" ∈ fs)
    (hm3 : "intern_reserved_pins" ∈ fs) (hm6 : "cmp_stash" ∈ fs)
    {Q0 Q1 Q2 Q2p Q3 Q4 : Mem → Prop} {V : Word → Prop}
    (h1 : StageSpec p "cap_check" Q0 fun _ => Q1)
    (h2 : StageSpec p "pb_check" Q1 fun _ => Q2)
    (h2p : StageSpec p "presize_tables" Q2 fun _ => Q2p)
    (h3 : StageSpec p "intern_reserved_pins" Q2p fun _ => Q3)
    (h4 : StageSpec p "builtin_prelude" Q3 fun _ => Q4)
    (e4 : StageSpecE p "builtin_prelude" [] Q3 V)
    (e5 : StageSpecE p "front_run" [] Q4 V)
    (n : Nat) (hn : n ≤ 2 ^ 62) (s₀ : St) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "check_c1" []
    ⦃fun _ _ => True; fun e => Q0 s₀.mem → e.cls ≠ 0 → V e.cls⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, checkC1L]
  cases n with
  | zero => vcgen [exec] <;> simp_all
  | succ n =>
    have hn' : n ≤ 2 ^ 62 := by omega
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs,
      (fun s => Triple.and_err (h1 n hn' s) (nv_at hnv hm1 n [] s)),
      (fun s => Triple.and_err (h2 n hn' s) (nv_at hnv hm2 n [] s)),
      (fun s => Triple.and_err (h2p n hn' s) (nv_at hnv hm2p n [] s)),
      (fun s => Triple.and_err (h3 n hn' s) (nv_at hnv hm3 n [] s)),
      (fun s => Triple.and_err (h4 n hn' s) (e4 n hn' s)),
      (e5 n hn' ·), (nv_at hnv hm6 n [] ·)]
    all_goals (try simp only [L.St.setLoc_mem,
      St.setLocs_cons, St.setLocs_nil, St.setLoc_loc, Cmp.eval, ite_true,
      bne_iff_ne, ne_eq, Decidable.not_not] at *)
    all_goals clear h1 h2 h2p h3 h4 e4 e5 hp
    all_goals grind (gen := 30) (ematch := 40) [lang_grind, Locals.init_cons_zero]

/-- **`check_c2()`'s error from its stages**: the solution's `front_run` and `undeclared_sorry` claim. -/
theorem checkC2_err_of_stages {p : Prog} (hp : p.lookup "check_c2" = some checkC2L)
    {fs : List FnName} (hnv : closedNV p fs = true)
    (hm6 : "prepare_prelude" ∈ fs) (hm7 : "intern_all_pins" ∈ fs) (_hm8 : "par_compact" ∈ fs)
    (hm9 : "build_index" ∈ fs) {Q4 Q5 Q6 : Mem → Prop} {V : Word → Prop}
    (h5 : StageSpec p "front_run" Q4 fun r m => r.headD 0 = 0 → Q5 m)
    (h6 : StageSpec p "prepare_prelude" Q5 fun _ => Q6)
    (e5 : StageSpecE p "front_run" [] Q4 V)
    (e6s : StageSpecE p "undeclared_sorry" [1] Q6 V)
    (n : Nat) (hn : n ≤ 2 ^ 62) (s₀ : St) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "check_c2" []
    ⦃fun _ _ => True; fun e => Q4 s₀.mem → e.cls ≠ 0 → V e.cls⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, checkC2L]
  cases n with
  | zero => vcgen [exec] <;> simp_all
  | succ n =>
    have hn' : n ≤ 2 ^ 62 := by omega
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64,
      (fun s => Triple.and_err (h5 n hn' s) (e5 n hn' s)),
      (fun s => Triple.and_err (h6 n hn' s) (nv_at hnv hm6 n [] s)), (e6s n hn' ·),
      (nv_at hnv hm7 n [] ·),
      (fun v s => nv_at hnv hm9 n [v] s)]
    all_goals (try simp only [L.St.setLoc_mem,
      St.setLocs_cons, St.setLocs_nil, St.setLoc_loc, Cmp.eval, ite_true, bne_iff_ne, ne_eq, Decidable.not_not] at *)
    all_goals clear h5 h6 e5 e6s hp
    all_goals grind (gen := 30) (ematch := 40) [lang_grind, Locals.init_cons_zero]

/-- **`check_c3(k)`'s error from its steps**: only the challenge's `undeclared_sorry` claims. -/
theorem checkC3_err_of_stages {p : Prog} (hp : p.lookup "check_c3" = some checkC3L)
    {fs : List FnName} (hnv : closedNV p fs = true)
    (hm0 : "cmp_sstash" ∈ fs) (hm1 : "index_to_solution" ∈ fs) (hm2 : "cmp_restore" ∈ fs)
    (hm3 : "prepare_prelude" ∈ fs) (hm4 : "side_records" ∈ fs) (hm5 : "solution_of" ∈ fs)
    (hm6 : "build_index" ∈ fs) (hm7 : "cmp_ext" ∈ fs) (hm8 : "par_compact" ∈ fs)
    (hm9 : "cmp_hdr_s" ∈ fs)
    {Q00 Q0 Q1 Q2 Q3 : Mem → Prop} {V : Word → Prop}
    (h0 : StageSpec p "cmp_sstash" Q00 fun _ => Q0)
    (h1 : StageSpecC p "index_to_solution" (fun c m => Q0 m ∧ CntAt c m) fun _ m => Q1 m)
    (h2 : StageSpec p "cmp_restore" Q1 fun _ => Q2)
    (h3 : StageSpec p "prepare_prelude" Q2 fun _ => Q3)
    (e3s : StageSpecE p "undeclared_sorry" [0] Q3 V)
    (k : Word) (n : Nat) (hn : n ≤ 2 ^ 62) (s₀ : St) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "check_c3" [k]
    ⦃fun _ _ => True; fun e => Q00 s₀.mem → e.cls ≠ 0 → V e.cls⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, checkC3L]
  cases n with
  | zero => vcgen [exec] <;> simp_all
  | succ n =>
    have hn' : n ≤ 2 ^ 62 := by omega
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, st64,
      (fun s => Triple.and_err (h0 n hn' s) (nv_at hnv hm0 n [] s)),
      (fun c s => Triple.and_err (h1 n hn' s c) (nv_at hnv hm1 n [c] s)),
      (fun s => Triple.and_err (h2 n hn' s) (nv_at hnv hm2 n [] s)),
      (fun s => Triple.and_err (h3 n hn' s) (nv_at hnv hm3 n [] s)), (e3s n hn' ·),
      (fun c s => nv_at hnv hm4 n [c] s), (fun c s => nv_at hnv hm5 n [c] s),
      (fun c s => nv_at hnv hm6 n [c] s), (nv_at hnv hm7 n [] ·),
      (fun v w s => nv_at hnv hm8 n [v, w] s), (fun v s => nv_at hnv hm9 n [v] s)]
    all_goals (try simp only [L.St.setLoc_mem, St.setLocs_cons, St.setLocs_nil, St.setLoc_loc] at *)
    all_goals clear h0 h1 h2 h3 e3s hp
    all_goals grind (gen := 30) (ematch := 40) [lang_grind, Locals.init_cons_zero, cntAt_self]

/-- **`check` fails only as the compared entry its mode word names does**: with the mode word
`4`, `5`, `6` or `7`, as `check_c1`, `check_c2`, `check_c3(0)`, `check_c3(1)`. -/
theorem check_err_dispatchC {p : Prog} (hp : p.lookup "check" = some checkL) (n : Nat) (s₀ : St)
    (E : Err → Prop)
    (h1 : ∀ s₁ : St, ⦃fun s => s = s₁⦄ invoke p (exec p n) "check_c1" []
      ⦃fun _ _ => True; fun e => s₁.mem = s₀.mem → s₀.mem.glob MODE = 4 → E e⦄)
    (h2 : ∀ s₁ : St, ⦃fun s => s = s₁⦄ invoke p (exec p n) "check_c2" []
      ⦃fun _ _ => True; fun e => s₁.mem = s₀.mem → s₀.mem.glob MODE = 5 → E e⦄)
    (h3 : ∀ (k : Word) (s₁ : St), ⦃fun s => s = s₁⦄ invoke p (exec p n) "check_c3" [k]
      ⦃fun _ _ => True; fun e => s₁.mem = s₀.mem →
        (s₀.mem.glob MODE = 6 ∨ s₀.mem.glob MODE = 7) → E e⦄)
    (hE : E (.abort 0)) :
    ⦃fun s => s = s₀⦄ invoke p (exec p (n + 1)) "check" []
    ⦃fun _ _ => True; fun e => (s₀.mem.glob MODE = 4 ∨ s₀.mem.glob MODE = 5 ∨
      s₀.mem.glob MODE = 6 ∨ s₀.mem.glob MODE = 7) → E e⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, checkL]
  vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, (h1 ·), (h2 ·), (h3 · ·),
    (L.invoke_loc p (exec p n) "check_a" [·] ·), (L.invoke_loc p (exec p n) "check_bs" [] ·), (L.invoke_loc p (exec p n) "check_bc" [] ·), (L.invoke_loc p (exec p n) "check_b" [] ·)]
  all_goals (try simp only at *)
  all_goals grind [lang_grind]

/-! ## The modes' claims -/

/-- **Mode `4`'s verdict claim**: a failing run of `check` from mode `4`'s memory with a class
other than `0` is the twin's compared run failing with that class. -/
theorem cmpV_a4 (bC bS pb : ByteArray) (h64 : System.Platform.numBits = 64) {sz : TieredArray → Nat}
    (hsz : ∀ s, sz s < 2 ^ 64) (hbC : bC.size < 2 ^ 63)
    (hpb : pb.size < 2 ^ 63) (e : Err)
    (hrun : cmpRun checkerProg (cmpM4 sz MODE bC pb) = .error e) (hk : e.cls ≠ 0) :
    TwinCompareStagesFail bC bS e.cls := by
  have hin : InputsOK bC pb sz := ⟨h64, hbC, hpb, hsz⟩
  obtain ⟨-, -, -, s4, -, -, -⟩ := stageSpecs_of_rels checkerRels checker_capStage
    checker_pbStage checker_irpStage checker_preludeStage checker_frontStage checker_prepareStage
    checker_pinsStage bC pb sz hin
  have s1 := StageSpec.of_rel (X := Unit) (fun _ => _) (fun _ => _)
    (fun _ => capStage_setG bC pb sz hin.2.2.2 4) fun m hm => ⟨(), hm, fun _ _ h => h⟩
  have s2 := StageSpec.of_rel (X := Unit) (fun _ => _) (fun _ => _)
    (fun _ => pbStage_setG bC pb sz hin.2.2.1 4) fun m hm => ⟨(), hm, fun _ _ h => h⟩
  have s2p := presizeStage bC pb sz 4 (p := checkerProg) (by chk_lk) (by chk_lk) (by chk_lk)
    (by chk_lk) (by chk_lk)
  have s3 : StageSpec checkerProg "intern_reserved_pins" (PsPre bC pb sz 4)
      (fun _ => Q3 bC (checkerRels bC pb sz)) := StageSpec.of_rel (X := Unit) (fun _ => _) (fun _ => _)
    (fun _ => irpStage_ps bC pb sz 4 hin.2.2.1) fun m hm => ⟨(), hm, fun _ _ h => h⟩
  have hc1 : checkerProg.lookup "check_c1" = some checkC1L := by chk_lk
  have hlc : checkerProg.lookup "check" = some checkL := by chk_lk
  have hmode : (cmpM4 sz MODE bC pb).glob MODE = 4 := by simp [cmpM4, Mem.setG]
  have hr := run_err hrun
  have hN : abiFuel = (abiFuel - 1) + 1 := by simp [abiFuel]
  rw [hN] at hr
  let n := abiFuel - 1
  have hn : n ≤ 2 ^ 62 := by simp [n, abiFuel]
  let s₀ : St := { mem := cmpM4 sz MODE bC pb, loc := Locals.init [] }
  have H := M.of_run_err (P := fun s => s = s₀) rfl hr
    (check_err_dispatchC hlc n s₀ (fun e => e.cls ≠ 0 → TwinCompareStagesFail bC bS e.cls)
      (fun s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e' hs hr' hm _ => by
        subst hs
        exact M.of_run_err (P := fun t => t = s) rfl hr'
          (checkC1_err_of_stages (Q0 := (· = loadMemM bC pb sz 4)) hc1 checkerProg_nv
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) s1 s2 s2p s3 s4 (cmpV_preludeStageE bC bS pb sz hin)
            (cmpV_frontCStageE bC bS pb sz hin) n hn s) (by rw [hm]; rfl))
      (fun s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ h5 => by
        rw [hmode] at h5; exact absurd h5 (by decide))
      (fun _ s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ h6 => by
        rw [hmode] at h6; exact absurd h6 (by decide))
      (fun h0 => absurd (by decide) h0))
  exact H (.inl hmode) hk

/-- **Mode `5`'s verdict claim**: after mode `4` returned `2^63`, a failing run of `check` from
mode `5`'s memory with a class other than `0` is the twin's compared run failing with that class. -/
theorem cmpV_a5 (bC bS pb : ByteArray) (h64 : System.Platform.numBits = 64) {sz : TieredArray → Nat}
    (hsz : ∀ s, sz s < 2 ^ 64) (hbC : bC.size < 2 ^ 63)
    (hbS : bS.size < 2 ^ 63) (hpb : pb.size < 2 ^ 63) (rs4 : List Word) (m4 : Mem)
    (h4 : cmpRun checkerProg (cmpM4 sz MODE bC pb) = .ok (rs4, m4))
    (hge4 : 2 ^ 63 ≤ (rs4.getD 0 0).toNat) (e : Err)
    (hrun : cmpRun checkerProg (cmpM5 MODE m4 bS) = .error e) (hk : e.cls ≠ 0) :
    TwinCompareStagesFail bC bS e.cls := by
  have hN : abiFuel < 2 ^ 62 := by simp [abiFuel]
  have hr4 : rs4.headD 0 ≠ 1 := fun e => by rw [L.getD_zero, e] at hge4; simp at hge4
  obtain ⟨-, hA4⟩ := checkC1_run bC bS pb _ ⟨h64, hbC, hpb, hsz⟩ abiFuel hN rs4 m4 h4 hr4
  have hQ4 : QS4 bC bS pb (sz) (cmpM5 MODE m4 bS) := by
    obtain ⟨sA, pre, sB, rC, sC, hpx, hR4, hst⟩ := hA4
    exact ⟨sA, pre, sB, rC, sC, hpx, hR4.frame0 (memFrame_setG _ _ _) rfl, ⟨hst.decls, hst.rok⟩⟩
  have hc2 : checkerProg.lookup "check_c2" = some checkC2L := by chk_lk
  have hlc : checkerProg.lookup "check" = some checkL := by chk_lk
  have hmode : (cmpM5 MODE m4 bS).glob MODE = 5 := by simp [cmpM5, Mem.setG]
  have hr := run_err hrun
  have hN' : abiFuel = (abiFuel - 1) + 1 := by simp [abiFuel]
  rw [hN'] at hr
  let n := abiFuel - 1
  have hn : n ≤ 2 ^ 62 := by simp [n, abiFuel]
  let s₀ : St := { mem := cmpM5 MODE m4 bS, loc := Locals.init [] }
  have H := M.of_run_err (P := fun s => s = s₀) rfl hr
    (check_err_dispatchC hlc n s₀ (fun e => e.cls ≠ 0 → TwinCompareStagesFail bC bS e.cls)
      (fun s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ h4' => by
        rw [hmode] at h4'; exact absurd h4' (by decide))
      (fun s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e' hs hr' hm _ => by
        subst hs
        exact M.of_run_err (P := fun t => t = s) rfl hr'
          (checkC2_err_of_stages hc2 checkerProg_nv (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel)
            (frontStageC_checker bC bS pb sz h64 hbS) (prepareStageC_checker bC bS pb sz)
            (cmpV_frontSStageE bC bS pb (sz) h64 hbS) (cmpV_sorrySStageE bC bS pb sz) n hn s) (by rw [hm]; exact hQ4))
      (fun _ s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ h6 => by
        rw [hmode] at h6; exact absurd h6 (by decide))
      (fun h0 => absurd (by decide) h0))
  exact H (.inr (.inl hmode)) hk

/-- **Modes `6` and `7`'s verdict claim**: after mode `5`'s index build (`FoldOn`, the challenge's
records), a failing run of `check` with the mode word `6` or `7`, from a memory that agrees with that
one's but in `OUT`, with a class other than `0`, is the twin's compared run failing with that class (the
challenge uses a `sorryAx` it does not declare before). -/
theorem cmpV_a67 {bC bS pb : ByteArray} {sz : TieredArray → Nat} (PS : PhaseS bC bS) {m₇ m : Mem}
    (hF : FoldOn bS pb sz PS.dsS PS.ipins PS.sE PS.IS PS.sF m₇ m) (hst : Stash m PS.pre PS.rC)
    (hk6 : Keep6 m PS.pre)
    (hsz6 : ∀ g ≤ 2, sz (sixArr g) = sz (eixArr g) ∧ sz (stxArr g) = sz (tixArr g))
    {m6 : Mem} (hO : OutEq m m6) (hmode : m6.glob MODE = 6 ∨ m6.glob MODE = 7) {e : Err}
    (hrun : cmpRun checkerProg m6 = .error e) (hk : e.cls ≠ 0) : TwinCompareStagesFail bC bS e.cls := by
  have hlc : checkerProg.lookup "check" = some checkL := by chk_lk
  have hc3 : checkerProg.lookup "check_c3" = some checkC3L := by chk_lk
  have hr := run_err hrun
  have hN' : abiFuel = (abiFuel - 1) + 1 := by simp [abiFuel]
  rw [hN'] at hr
  let n := abiFuel - 1
  have hn : n ≤ 2 ^ 62 := by simp [n, abiFuel]
  let s₀ : St := { mem := m6, loc := Locals.init [] }
  have h67 : ¬ (m6.glob MODE = 4 ∨ m6.glob MODE = 5) := by
    rcases hmode with h | h <;> rw [h] <;> decide
  have h0 : StageSpec checkerProg "cmp_sstash" (OutEq m) (fun _ => OutEq m) :=
    fun n _ s₀ => triple_post (cmpSStash_spec checkerProg (by chk_lk) n s₀) fun _ _ h =>
      ⟨h.1, fun hp => by rw [h.2.2]; exact hp.sstash⟩
  have H := M.of_run_err (P := fun s => s = s₀) rfl hr
    (check_err_dispatchC hlc n s₀ (fun e => e.cls ≠ 0 → TwinCompareStagesFail bC bS e.cls)
      (fun s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ h4' =>
        absurd (.inl h4') h67)
      (fun s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun _ _ _ _ _ h5 =>
        absurd (.inr h5) h67)
      (fun k s₁ => M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e' hs hr' hm _ => by
        subst hs
        exact M.of_run_err (P := fun t => t = s) rfl hr'
          (checkC3_err_of_stages hc3 checkerProg_nv (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
            h0 (moveStep6 (PS := PS) (m₇ := m₇) hF hsz6) (restoreStep6 (PS := PS) (m := m))
            (prepStep6 hF hst hk6) (cmpV_sorryCStageE hF hst hk6) k n hn s) (by rw [hm]; exact hO))
      (fun h0 => absurd (by decide) h0))
  exact H (.inr (.inr hmode)) hk

end L.Checker
