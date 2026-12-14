module

public import ConAgua.Front.FrontPreOK1
public import ConAgua.Front.IndApplyRefine9
import ConAgua.Front.IndFieldsLink3
import ConAgua.Front.IndInstallRefine5
public import Std.Tactic.BVDecide.Normalize.Prop
import ConAgua.Checker.NoVerdictTree
import ConAgua.Front.IndApplyRefine
import ConAgua.Front.IndInstallRefine3
import ConAgua.Front.IndInstallRefine4
public import ConAgua.Front.IndApplySpec2
public import ConAgua.Front.IndFieldsSpec
import all ConAgua.Front.IndApply
import ConAgua.L.WordOff

@[expose] public section

/-!
# The frontend's records, word by word, II: an inductive line (lane `pipeline`)

`apply_ind`'s unified model and refinement (`applyInd_ref`): a successful `apply_ind` (on
con-leche's `ok` path of the block's scan) is the twin's `.ind` arm and appends one record of kind
`6` whose block offset is the old top of `DLP` plus one, changing neither the old records nor the
pool up to its old top (`DGrow`); its failure is the line's verdict. `installW_grow` is the first part of
`installW_twin`'s proof (`IndInstallRefine5.lean`, up to the record's push): the frames come out of
the twin's install loop (`instGo_twin`), so the twin's hypotheses stay.
-/

set_option experimental.vcgen true

open L.Arena
open ConRon.Arena
open ConRon.Arena.Frontend
open Std.WP
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec CVRec RuleRec DeclRec scanIndDecl)


namespace L.Front.Ind

theorem DGrow.ofDK {m m₁ m' : Mem} (hk : DK m m₁) (hg : DGrow m₁ m') : DGrow m m' := by
  have hc : dcnt m₁ = dcnt m := by simp only [dcnt, hk.1]
  have ht : dtop m₁ = dtop m := by simp only [dtop, hk.2]
  refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun x h1 h2 => hg.new x (by omega) h2, by
    have := hg.top; omega⟩
  · rw [hg.decl j h1 (by omega), hk.1]
  · rw [hg.dlp j h1 (by omega), hk.2]

/-! ## `apply_ind`: one model and one refinement -/

/-- **`apply_ind`'s unified model**: `ind_fields` (outside the verdict closure) lifted,
`validate_ind_d` through its run (its input bytes kept, `Keep`, come from the run), `install_ind_d`
by its unified model. -/
l_model applyInd_specE (p : Prog) (hf : p.lookup "apply_ind" = some applyInd)
    (hAL : IndApplyLookups p) (hII : IndInstallLookups p)
  fns [hf ↦ applyIndE] specs [callW_spec p n "ind_fields", install_specE p hAL hII n]
  grind [arena_grind] unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- `validateIndD`'s verdict is the `.ind` line's. -/
theorem claimR_of_validate {st : StateD} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} {a : AState} {e : Err}
    (h : VerdictClaimL (ConRon.Arena.Frontend.validateIndD st tys cts rcs) a e) :
    VerdictClaimR (applyRecord st (.decl (.ind tys cts rcs))) a e := by
  intro hk
  have hrun : (applyRecord st (.decl (.ind tys cts rcs))).run a =
      (processLineCoreD st (.ind tys cts rcs)).run a := rfl
  rcases h hk with ⟨ce, hce, hc⟩ | ⟨v, a', hv, hc⟩
  · refine .inl ⟨ce, ?_, hc⟩
    rw [hrun]; unfold processLineCoreD
    simp only [StateT.run_bind, show (ConRon.Arena.Frontend.validateIndD st tys cts rcs).run a = _ from hce]
    rfl
  · refine .inr ⟨v, a', ?_, hc⟩
    rw [hrun]; unfold processLineCoreD
    simp only [StateT.run_bind, show (ConRon.Arena.Frontend.validateIndD st tys cts rcs).run a = _ from hv]
    rfl

/-- What `apply_ind`'s error arms assume: the no-verdict closure (the lifted callees,
`validate_ind_d`'s spec) and the twin's name reads (`validate_ref`'s `XV`). -/
structure ApplyIndG (p : Prog) (st : StateD) (a : AState) : Prop where
  nv : closedNV p _root_.L.Checker.nvFns = true
  xv : XV st a

/-- What a successful `apply_ind` from `m` gives at `m'`: the twin's `.ind` arm accepts (the state
`a` unchanged) at a related state, the arena kept, the mode kept, one record appended. -/
structure ApplyIndPost (st : StateD) (a : AState) (tys : List IndTypeRec) (cts : List IndCtorRec)
    (rcs : List IndRecRec) (m m' : Mem) : Prop where
  twin : ∃ st', (processLineCoreD st (.ind tys cts rcs)).run a = .ok (.inl st', a) ∧ StateDR m' st'
  arena : ArenaD m' a
  mode : ModeOK m → ModeOK m'
  grow : DGrow m m'

/-- **`apply_ind` refines the `.ind` arm of `processLineCoreD`, both outcomes**: on con-leche's
`ok` path of the block's scan (`scanIndDecl`), `ind_fields` gives the three lists
(`indFields_link`), `validate_ind_d` the twin's `validateIndD` (`validate_ref`: its verdict
`.inr (ordered, nPd)`, or its record verdict, the line's), `install_ind_d` its `installIndD`
(`installW_twin`, `installW_grow`). -/
@[refines_part ConRon.Arena.Frontend.processLineCoreD "inductive"]
theorem applyInd_ref {p : Prog} (hAL : IndApplyLookups p) (hFI : IndFieldLookups p)
    (hII : IndInstallLookups p) {b : ByteArray} (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (n : Nat) {m : Mem} {a : AState} {st : StateD} (hm : m.arr8 IN = b.data)
    (hA : ArenaD m a) (hD : StateDR m st) (hok : ConRon.Bridge.StateOK a) {v : USize}
    {tys : List IndTypeRec} {cts : List IndCtorRec} {rcs : List IndRecRec} {e : USize}
    (hscan : scanIndDecl b v = .ok (.ind tys cts rcs) e) :
    RefC (ApplyIndG p st a) (applyIndE p n m v.toUInt64) (fun x => ApplyIndPost st a tys cts rcs m x.2)
      (VerdictClaimR (applyRecord st (.decl (.ind tys cts rcs))) a) := by
  have hno := hAL.decl.expr.no_st8
  cases n with
  | zero => simp only [applyIndE, RefC_error]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  rw [applyIndE.arm1]
  -- `ind_fields`
  rcases h1 : callW p n "ind_fields" [v.toUInt64] m with _ | ⟨r, m₁⟩
  · rw [liftE_none, applyIndE.k_ind_fields.none]; exact fun _ hk => absurd (by simp) hk
  rw [liftE_some, applyIndE.k_ind_fields.arm1]
  obtain ⟨s1, rfl, ⟨-, hW1⟩, hK1, -⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (Triple.keep hno (indFields_spec p hFI b.data hsize
      (L.Scan.SlowOK.escOK p b.data hsize hFI.slow h64) n ⟨m, Locals.init []⟩ hm v.toUInt64)) h1
  have hifs := hD.ifs
  obtain ⟨to, tn, co, cn, ro, rn, rfl, hF, hfR⟩ :=
    indFields_link b h64 hsize m s1.mem ⟨by omega, by omega⟩ v tys cts rcs e hscan _ hW1
  have hfr1 : MemFrame [IFR, IFL] [] m s1.mem := hfR.1
  have hRoom : Room s1.mem := hfR.2
  simp only [List.headD_cons, List.tail_cons]
  have hA1 : ArenaD s1.mem a :=
    ⟨ArenaR.frame_ext _ _ (by simp [IFR, IFL]) (by simp) _ _ hfr1 _ hA.base,
      DerR.frameT hfr1 (by simp [IFR, IFL]) hA.der⟩
  have hD1 : StateDR s1.mem st := hD.frame hfr1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hs1 : (s1.mem.arr64 IFR).size = (m.arr64 IFR).size := hfr1.size IFR
  have hs1' : (s1.mem.arr64 IFL).size = (m.arr64 IFL).size := hfr1.size IFL
  have hT1 : TopOK s1.mem := ⟨by have := hRoom.2.1; exact this, Nat.le_of_lt hRoom.2.2.2⟩
  have hIFR1 : topN s1.mem IFR < 2 ^ 62 := by have := hRoom.2.2.1; omega
  have hV := validate_ref hA1.base hD1 hok hT1 hF hIFR1 p n (st := st)
  have hsV := validate_specE p hAL n ⟨s1.mem, Locals.init []⟩ to tn co cn ro rn
  -- `validate_ind_d`
  cases h2 : callE p n "validate_ind_d" [to, tn, co, cn, ro, rn] s1.mem with
  | error e2 =>
    rw [applyIndE.k_validate_ind_d.none]
    exact fun hG => claimR_of_validate
      (RefC.run_err hsV (fun _ h0 h => absurd h0 h) hG.nv hG.xv hV h2)
  | ok q2 =>
  obtain ⟨q, m₂⟩ := q2
  rw [applyIndE.k_validate_ind_d.arm1]
  obtain ⟨s2, hs2, -, hV2⟩ := RefC.run_ok hsV hV h2
  obtain ⟨s2', hs2', -, hK2, -⟩ := triple_of_callW (s₀ := ⟨s1.mem, Locals.init []⟩)
    (Triple.keep hno (callW_spec p n "validate_ind_d" [to, tn, co, cn, ro, rn] ⟨s1.mem, Locals.init []⟩))
    (callW_of_callE h2)
  rw [hs2] at hV2
  rw [hs2'] at hK2
  obtain ⟨⟨ordered, V1, V4, V7⟩, V2, V3, V5, V6, V5T, V6T, V8⟩ := hV2
  dsimp only at V1 V2 V3 V4 V5 V6 V7 V8 V5T V6T
  -- `install_ind_d`
  have hm2 : m₂.arr8 IN = b.data := by rw [hK2.arr8, hK1.arr8]; exact hm
  generalize q.headD 0 = oo at *
  generalize q.tail.tail.headD 0 = np at *
  generalize q.tail.headD 0 = tf at *
  have hfr2 := V2.frame
  have hA2 : ArenaD m₂ a :=
    ⟨ArenaR.frame_ext _ _ (by simp [IFL, LH]) (by simp) _ _ hfr2 _ hA1.base,
      DerR.frameT hfr2 (by simp [IFL, LH]) hA1.der⟩
  have hD2 : StateDR m₂ st := hD1.frame hfr2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hifr2 : m₂.arr64 IFR = s1.mem.arr64 IFR := V2.ifr
  have hs2'' : (m₂.arr64 IFL).size = (m.arr64 IFL).size := by rw [hfr2.size IFL, hs1']
  have hIFR2 : topN m₂ IFR < 2 ^ 62 := by unfold topN wd; rw [hifr2]; exact hIFR1
  have hIFL2 : topN m₂ IFL < 2 ^ 62 := by have := V3.2; omega
  have hI := install_ref hAL hII hsize n hA2 hD2 hm2 (hF.ext V2) hIFR2 hIFL2 V4 (by omega) (by omega) V7
    (by omega) (oo := oo) (tf := tf) (np := np)
  rcases h3 : installE p n m₂ to tn oo tf cn ro rn np with e3 | ⟨r3, m₃⟩
  · rw [h3] at hI; rw [applyIndE.k_install_ind_d.none]
    intro hG hk
    obtain ⟨ce, hce, hc⟩ := hI hG.nv hk
    refine .inl ⟨ce, ?_, hc⟩
    show (processLineCoreD st (.ind tys cts rcs)).run a = _
    unfold processLineCoreD
    simp only []
    rw [run_bind _ _ a _ V1]
    simp only []
    exact run_bind_err' hce _
  rw [h3] at hI
  rw [applyIndE.k_install_ind_d.arm1]
  obtain ⟨⟨st', I1, I3⟩, I2, I4, I5⟩ := hI
  dsimp only at I1 I2 I3 I4 I5
  have hk : DK m m₂ := (DK.ofFrame hfr1 (by decide) (by decide)).trans
    (DK.ofFrame hfr2 (by decide) (by decide))
  refine ⟨⟨st', ?_, I3⟩, I2, fun hmo => MemFrame.modeOK I4 (by simp) (by simp)
    (MemFrame.modeOK hfr2 (by decide) (by decide) (MemFrame.modeOK hfr1 (by simp) (by simp) hmo)),
    DGrow.ofDK hk I5⟩
  unfold processLineCoreD
  simp only []
  rw [run_bind _ _ a _ V1]
  simp only []
  rw [run_bind _ _ a _ I1]
  rfl


end L.Front.Ind
