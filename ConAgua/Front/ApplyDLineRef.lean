module

public import ConAgua.Front.FrontPreOK2
public import ConAgua.Front.IndApplySpec3
public import ConAgua.Front.FieldsDeclSpec
import ConAgua.Checker.NoVerdictTree
import ConAgua.Front.FieldsDeclLink
import all ConAgua.Front.ApplyDecl
import all ConAgua.Front.IndApply
import all ConAgua.Front.Line

@[expose] public section

/-!
# A declaration line, both outcomes: `decl_kind`, `apply_decl`, `apply_dline`

One unified model and one refinement per function (`docs/design/unifiede.md`). The twin reports a
declined line as a value (`RecordVerdict`), so each refinement is a `RefC` whose error half is the
line's record verdict (`VerdictClaimR`), as `apply_ind`'s (`applyInd_ref`, `FrontPreOK2.lean`):

* `declKind_ref`: an ok `decl_kind` returns the record's kind and hint word (`DeclKindOk`); a
  failing one is con-ron's decline of the line (an unsafe axiom or opaque, a definition that is not
  `safe`) or its failure (an unknown quotient kind).
* `applyDecl_ref`: an ok `apply_decl` is the twin's declaration step with the record appended
  (`ApplyDeclPost`: `declPush_refines`, `declPush_grow`, `declPush_mode`); a failing one is
  `decl_cv`'s (`declCv_ref`: `parseCVD` fails), `decl_kind`'s, the twin's `parseCVD` having run
  (`decl_cv` first, `DeclCvPost`), or the value's read (`getDeclD` fails).
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend hiding StateD RecordVerdict applyLine parseBytes ParseResultD
open ConAgua.Front.FieldsLink
open L.Front.Fields (DFld NONE declLineN DeclFieldLookups recDeclLine_spec)

set_option experimental.vcgen true

namespace L.Front

/-! ## A declaration line's push -/

/-- **A declaration line appends one record of table handles**: after `decl_cv` (`m` to `m₁`,
`DeclCvPost`), the push of a record of kind `k` whose value word `v` is a 32-bit handle (the
record `apply_decl` writes after `decl_kind`'s `(k, q)`). -/
theorem declPush_grow (b : ByteArray) (m m₁ m' : Mem) (st : StateD) (hD : StateDR m st)
    {k q v : Word} (hk5 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) (f : Fields.DFld) {r : List Word}
    (hC : DeclCvPost b st m f r m₁)
    (hpu : pushW m₁ k (tblW m NID f.name) (rdW (m.arr64 DLP) 0) (lsCntN b.data (f.lps + 1) 0)
      (tblW m EID f.type) v q f.hn = some m') (hv : v.toNat < 2 ^ 32) : DGrow m m' := by
  have hk6 : k ≠ 6 := by rcases hk5 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hwn := (hD.names.read _ _ _ _ hC.name).2
  have hwt := (hD.exprs.read _ _ _ _ hC.type).2
  obtain ⟨-, -, F2, F3, F4, -, F7, -, -, -⟩ := hC.lp
  simp only [UInt64.toNat_zero, Nat.add_zero] at F3 F4
  have hDR := hD.decls
  have hps := hDR.psize
  have hptop := hDR.ptop
  have hrd : rdW (m.arr64 DLP) 0 = (m.arr64 DLP)[0]?.getD 0 := rfl
  have hm'D : m₁.arr64 DECL = m.arr64 DECL := F2.1 DECL (by decide) (by decide)
  have hds : (m₁.arr64 DECL).size < 2 ^ 63 := by rw [hm'D]; exact hDR.dsize
  obtain ⟨G1, G2, -, G4, G5, w0, w1, -, -, w4, w5, -, -⟩ :=
    pushW_facts m₁ m' _ _ _ _ _ _ _ _ _ rfl hpu hds
  have hc1 : (rdW (m₁.arr64 DECL) 0 + 1).toNat = (rdW (m₁.arr64 DECL) 0).toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  have hcnt : dcnt m = (rdW (m₁.arr64 DECL) 0).toNat := by rw [hm'D]; rfl
  have hcnt' : dcnt m' = dcnt m + 1 := by
    rw [show dcnt m' = (rdW (m₁.arr64 DECL) 0 + 1).toNat by unfold dcnt; rw [G4]; rfl, hc1, hcnt]
  have hm'P : m'.arr64 DLP = m₁.arr64 DLP := G1.1 DLP (by decide) (by decide)
  refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_, fun x h1 h2 => ?_, ?_⟩
  rotate_right
  · simp only [dtop, hm'P, F7, Option.getD_some]
    rw [← hrd, UInt64.toNat_add]
    omega
  · rw [G5 j h1 (by omega), hm'D]
  · rw [hm'P]; exact F4 j h1 (by simp only [dtop] at h2; rw [hrd]; omega)
  · have hx : x = (rdW (m₁.arr64 DECL) 0).toNat := by omega
    subst hx
    refine ⟨fun _ => ⟨by rw [w1]; exact hwn, by rw [w4]; exact hwt, by rw [w5]; exact hv⟩,
      fun h6 => absurd (w0.symm.trans h6) hk6⟩

/-- A declaration line keeps the mode: it writes `DLP` (`decl_cv`) and `DECL` (the push) only. -/
theorem declPush_mode (b : ByteArray) (m m₁ m' : Mem) (st : StateD) (hD : StateDR m st) (f : Fields.DFld)
    {r : List Word} (hC : DeclCvPost b st m f r m₁) {k q v : Word}
    (hpu : pushW m₁ k (tblW m NID f.name) (rdW (m.arr64 DLP) 0) (lsCntN b.data (f.lps + 1) 0)
      (tblW m EID f.type) v q f.hn = some m') (hmo : ModeOK m) : ModeOK m' := by
  have hm'D : m₁.arr64 DECL = m.arr64 DECL := hC.lp.frame.1 DECL (by decide) (by decide)
  have hds : (m₁.arr64 DECL).size < 2 ^ 63 := by rw [hm'D]; exact hD.decls.dsize
  obtain ⟨G1, -⟩ := pushW_facts m₁ m' _ _ _ _ _ _ _ _ _ rfl hpu hds
  exact MemFrame.modeOK G1 (by simp) (by simp)
    (MemFrame.modeOK hC.lp.frame (by simp) (by simp) hmo)


/-! ## `decl_kind` -/

/-- **`decl_kind`'s unified model** (no callees). -/
l_model declKind_specE (p : Prog) (hf : p.lookup "decl_kind" = some declKind)
  fns [hf ↦ declKindE] grind [arena_grind] unified

/-- What `decl_kind`'s error arms assume: the record the fields stand for (`DeclR`), the scanner's
`safety` and quotient-kind converses (`DeclSafeR`, `DeclQuotR`), and that the twin's `parseCVD` of
the record succeeds (`apply_decl` runs `decl_cv`, con-ron's `parseCVD`, first). -/
structure DeclKindG (b : ByteArray) (st : StateD) (d : DeclRec) (f : DFld) : Prop where
  dr : DeclR b d f
  safe : DeclSafeR d f
  quot : DeclQuotR d f
  parse : ∀ cv, declCv? d = some cv → ∃ cvp, parseCVD st cv = pure cvp

/-- A `quot` record whose kind is none of the four fails (`processLineCoreD`'s `.invalid`). -/
theorem quotUnknown_run (st : StateD) (a : AState) (cv : CVRec) (cvp : IConstantVal)
    (hpc : parseCVD st cv = pure cvp) (k : String)
    (hk : ¬ (k = "type" ∨ k = "ctor" ∨ k = "lift" ∨ k = "ind")) :
    ∃ s, (applyRecord st (.decl (.quot cv k))).run a = .error (.invalid s) := by
  simp only [not_or] at hk
  obtain ⟨h1, h2, h3, h4⟩ := hk
  refine ⟨s!"unknown quotient kind {ConLeche.Display.str k}", ?_⟩
  simp [ConRon.Arena.Frontend.applyRecord, ConRon.Arena.Frontend.applyDeclD,
    ConRon.Arena.Frontend.processLineCoreD, hpc]
  rfl

/-- **`decl_kind`, both outcomes**: an ok run returns the record's kind and hint word
(`DeclKindOk`) and keeps the memory; a failure of class `≠ 0` is the twin's decline of the line. -/
theorem declKind_ref (p : Prog) (m : Mem) (b : ByteArray) (st : StateD) (a : AState) (f : DFld)
    (d : DeclRec) :
    RefC (DeclKindG b st d f) (declKindE p m f.pl f.hk f.hn f.flag)
      (fun x => x.2 = m ∧ DeclKindOk f.pl f.hk f.hn f.flag (x.1.headD 0) (x.1.tail.headD 0))
      (VerdictClaimR (applyRecord st (.decl d)) a) := by
  unfold declKindE
  repeat' split
  all_goals first
    | exact fun _ hk => absurd (by decide) hk
    | refine ⟨rfl, ?_⟩
    | skip
  · -- unsafe axiom
    rename_i h20 _ h1
    intro hG hk
    cases d with
    | ax cv u =>
      obtain ⟨-, -, hfl⟩ := hG.dr
      have hu : u = true := by cases u <;> simp_all
      subst hu
      obtain ⟨cvp, hpc⟩ := hG.parse cv rfl
      exact .inr ⟨_, a, axUnsafe_run st a cv cvp hpc, by decide⟩
    | _ => exact absurd (h20.symm.trans hG.dr.1) (by decide)
  · simp_all [DeclKindOk]
  · -- definition with a safety other than `safe`
    rename_i h20 h21 h1 h2 h0
    intro hG hk
    cases d with
    | defn cv v h s =>
      have hs : s ≠ "safe" := fun hs => hG.safe cv v h s rfl hs h0
      obtain ⟨cvp, hpc⟩ := hG.parse cv rfl
      obtain ⟨w, hw⟩ := defnSafety_run st a cv cvp hpc v h s hs
      exact .inr ⟨_, a, hw, by
        simp [ConRon.Arena.Frontend.RecordVerdict.toError, Err.cls, R_DEFINITION_WITH_SAFETY]⟩
    | _ => exact absurd (h21.symm.trans hG.dr.1) (by decide)
  · rename_i h20 h21 h1 h3 h3n
    refine .inr (.inl ⟨h21, Decidable.not_not.mp h1, rfl, rfl, fun h => h3 (.inl h),
      UInt64.not_lt.mp fun h => h3 (.inr h), by simpa [NONE] using h3n⟩)
  · simp_all [DeclKindOk]
  · -- unsafe opaque
    rename_i _ _ _ h23 _ h1
    intro hG hk
    cases d with
    | opaq cv v u =>
      obtain ⟨-, -, -, hfl⟩ := hG.dr
      have hu : u = true := by cases u <;> simp_all
      subst hu
      obtain ⟨cvp, hpc⟩ := hG.parse cv rfl
      exact .inr ⟨_, a, opaqUnsafe_run st a cv cvp hpc v, by decide⟩
    | _ => exact absurd (h23.symm.trans hG.dr.1) (by decide)
  · simp_all [DeclKindOk]
  · -- an unknown quotient kind
    rename_i h24 h5 h0
    intro hG hk
    cases d with
    | quot cv k =>
      have hk4 : ¬ (k = "type" ∨ k = "ctor" ∨ k = "lift" ∨ k = "ind") :=
        fun hk4 => hG.quot cv k rfl hk4 h0
      obtain ⟨cvp, hpc⟩ := hG.parse cv rfl
      obtain ⟨s, hs⟩ := quotUnknown_run st a cv cvp hpc k hk4
      exact .inl ⟨_, hs, rfl⟩
    | _ => exact absurd (h24.symm.trans hG.dr.1) (by decide)
  · rename_i h24 h5 h0 h4
    refine .inr (.inr (.inr (.inr ⟨h24, rfl, rfl, h0, UInt64.not_lt.mp h4⟩)))

/-! ## `apply_decl` -/

/-- **`apply_decl`'s unified model**: `decl_cv`, `decl_kind` and the value's read by their unified
models, `decl_push` (outside the verdict closure) lifted. -/
l_model applyDecl_specE (p : Prog) (hE : DeclLookups p)
  fns [hE.apply_decl ↦ applyDeclE]
  specs [declCv_specE p hE n, declKind_specE p hE.decl_kind n, exprGet_specE p hE.expr n,
    callW_spec p n "decl_push"]
  grind [arena_grind] unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- What `apply_decl`'s error arms assume: the no-verdict closure (the lifted callees) and the
scanner's `safety` and quotient-kind converses for the line (`decl_kind`'s declines and reject). -/
structure ApplyDeclG (p : Prog) (d : DeclRec) (f : DFld) : Prop where
  nv : closedNV p _root_.L.Checker.nvFns = true
  safe : DeclSafeR d f
  quot : DeclQuotR d f

/-- What a successful `apply_decl` from `m` gives at `m'`: the twin's declaration step accepts (the
state `a` unchanged) at a related state, the arena kept, the mode kept, one record appended. -/
structure ApplyDeclPost (st : StateD) (a : AState) (d : DeclRec) (m m' : Mem) : Prop where
  twin : ∃ st', (applyRecord st (.decl d)).run a = .ok (.inl st', a) ∧ StateDR m' st'
  arena : ArenaD m' a
  mode : ModeOK m → ModeOK m'
  grow : DGrow m m'

/-- A failure of `parseCVD` is the declaration line's (`processLineCoreD` reads the common data
first, every kind but `inductive`). -/
theorem claimR_of_parseCVD {st : StateD} {a : AState} {d : DeclRec} {cv : CVRec} {e : Err}
    (hcv : declCv? d = some cv) (h : ErrClaim (parseCVD st cv) a e) :
    VerdictClaimR (applyRecord st (.decl d)) a e := fun hk => by
  cases d <;> simp only [declCv?, Option.some.injEq, reduceCtorEq] at hcv <;> subst hcv
  all_goals exact .inl (ErrClaim.bind_left h hk)

/-- **A declaration's value read that misses is the line's failure**: kinds `2`‥`4` (a `safe`
definition, a theorem, an opaque that is not `unsafe`), the common data read, the value unbound. -/
theorem valueFail_run {b : ByteArray} {st : StateD} {a : AState} {d : DeclRec} {f : DFld}
    (hR : DeclR b d f) {k q : Word} (hks : DeclKindOk f.pl f.hk f.hn f.flag k q)
    (hk : k = 2 ∨ k = 3 ∨ k = 4) {cvp : IConstantVal}
    (hpc : ∀ cv, declCv? d = some cv → parseCVD st cv = pure cvp) (hne : f.value ≠ NONE)
    (hv : st.exprs.get? f.value.toNat = none) :
    ∃ s, (applyRecord st (.decl d)).run a = .error (.invalid s) := by
  cases d with
  | defn cv v h sf =>
    obtain ⟨hpl, -, hvv, -, hsf⟩ := hR
    rcases hks with ⟨h1, -⟩ | ⟨-, h0, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      (try (rw [hpl] at h1; exact absurd h1 (by decide)))
    have hs := hsf h0
    subst hs
    rw [hvv hne] at hv
    exact ⟨_, by simp [ConRon.Arena.Frontend.applyRecord, ConRon.Arena.Frontend.applyDeclD,
      ConRon.Arena.Frontend.processLineCoreD, hpc cv rfl, getDeclD,
      ConRon.Arena.Frontend.StateD.expr, hv]; rfl⟩
  | thm cv v =>
    obtain ⟨hpl, -, hvv⟩ := hR
    rw [hvv hne] at hv
    exact ⟨_, by simp [ConRon.Arena.Frontend.applyRecord, ConRon.Arena.Frontend.applyDeclD,
      ConRon.Arena.Frontend.processLineCoreD, hpc cv rfl, getDeclD,
      ConRon.Arena.Frontend.StateD.expr, hv]; rfl⟩
  | opaq cv v u =>
    obtain ⟨hpl, -, hvv, hfl⟩ := hR
    rcases hks with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h0, -⟩ | ⟨h1, -⟩ <;>
      (try (rw [hpl] at h1; exact absurd h1 (by decide)))
    have hu : u = false := by cases u <;> simp_all
    subst hu
    rw [hvv hne] at hv
    exact ⟨_, by simp [ConRon.Arena.Frontend.applyRecord, ConRon.Arena.Frontend.applyDeclD,
      ConRon.Arena.Frontend.processLineCoreD, hpc cv rfl, getDeclD,
      ConRon.Arena.Frontend.StateD.expr, hv]; rfl⟩
  | ax cv u =>
    obtain ⟨hpl, -⟩ := hR
    rcases hks with ⟨-, -, rfl⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      first | (rw [hpl] at h1; exact absurd h1 (by decide)) | (simp at hk)
  | quot cv kd =>
    obtain ⟨hpl, -⟩ := hR
    rcases hks with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, rfl, -⟩ <;>
      first | (rw [hpl] at h1; exact absurd h1 (by decide)) | (simp at hk)
  | ind tys cts rcs =>
    have hpl : f.pl = 25 := hR.1
    rcases hks with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      (rw [hpl] at h1; exact absurd h1 (by decide))

/-- **`apply_decl` refines the declaration arms of `processLineCoreD`, both outcomes**: on fields
`f` that con-leche's scanner relates to the record `d` (`DeclR`, not `inductive`), `decl_cv` is
con-ron's `parseCVD` (`declCv_ref`), `decl_kind` its declines and its quotient-kind reject
(`declKind_ref`), the value's read `getDeclD`, and the record pushed its declaration
(`declPush_refines`); a failure of class `≠ 0` is the line's record verdict. -/
@[refines_part ConRon.Arena.Frontend.processLineCoreD "axiom, def, thm, opaque, quot"]
theorem applyDecl_ref {p : Prog} (hE : DeclLookups p) {b : ByteArray} (hb : b.data.size < 2 ^ 63)
    (n : Nat) {m : Mem} {a : AState} {st : StateD} (hm : m.arr8 IN = b.data) (hA : ArenaD m a)
    (hD : StateDR m st) {f : DFld} {d : DeclRec} (hR : DeclR b d f) (h25 : f.pl ≠ 25) :
    RefC (ApplyDeclG p d f) (applyDeclE p n m f.pl f.name f.lps f.type f.value f.hk f.hn f.flag)
      (fun x => ApplyDeclPost st a d m x.2) (VerdictClaimR (applyRecord st (.decl d)) a) := by
  have hcv : ∃ cv, declCv? d = some cv ∧ CVR b cv f := by
    cases d with
    | ax cv _ => exact ⟨cv, rfl, hR.2.1⟩
    | defn cv _ _ _ => exact ⟨cv, rfl, hR.2.1⟩
    | thm cv _ => exact ⟨cv, rfl, hR.2.1⟩
    | opaq cv _ _ => exact ⟨cv, rfl, hR.2.1⟩
    | quot cv _ => exact ⟨cv, rfl, hR.2.1⟩
    | ind _ _ _ => exact absurd hR.1 h25
  obtain ⟨cv, hdc, hcvR⟩ := hcv
  cases n with
  | zero => simp only [applyDeclE, RefC_error]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [applyDeclE]
  -- `decl_cv`
  have hC := declCv_ref p hE b hb st a n m hD.lkR hm f cv hcvR
  rcases h1 : declCvE p n m f.name f.lps f.type with e1 | ⟨r1, m₁⟩
  · -- a reject: the twin's `parseCVD` fails
    rw [h1] at hC
    rw [applyDeclE.k_decl_cv.none]
    exact fun hG => claimR_of_parseCVD hdc (hC hG.nv)
  rw [h1] at hC
  replace hC : DeclCvPost b st m f r1 m₁ := hC
  obtain rfl := hC.ret
  rw [applyDeclE.k_decl_cv.arm1]
  have hP : ∀ cv', declCv? d = some cv' → ∃ cvp, parseCVD st cv' = pure cvp := fun cv' h' => by
    rw [hdc] at h'; cases h'; exact ⟨_, hC.parse cv hcvR⟩
  -- `decl_kind`
  have hK := declKind_ref p m₁ b st a f d
  rcases h2 : declKindE p m₁ f.pl f.hk f.hn f.flag with e2 | ⟨r2, m₂⟩
  · rw [applyDeclE.k_decl_kind.none]
    rw [h2] at hK
    exact fun hG => hK ⟨hR, hG.safe, hG.quot, hP⟩
  rw [h2] at hK
  obtain ⟨hm₂, hks⟩ := hK
  dsimp only at hm₂ hks
  subst m₂
  have hk5 := hks.k5
  have hT := hD.exprs.frame hC.lp.frame (.inr (.inr rfl))
    (by intro x hx; simp at hx; subst hx; decide) (by simp)
  -- the value and the push: `declPush_refines`' record
  have fin : ∀ v m', pushW m₁ (r2.headD 0) (tblW m NID f.name) (rdW (m.arr64 DLP) 0)
      (lsCntN b.data (f.lps + 1) 0) (tblW m EID f.type) v (r2.tail.headD 0) f.hn = some m' →
      ((r2.headD 0 = 2 ∨ r2.headD 0 = 3 ∨ r2.headD 0 = 4) →
        tblOK m₁ EID f.value = true ∧ v = tblW m₁ EID f.value) → v.toNat < 2 ^ 32 →
      ApplyDeclPost st a d m m' := fun v m' hpu hv hv32 => by
    obtain ⟨st', hp, hA', hD'⟩ := declPush_refines b m m₁ m' a st hA hD f d hR hC hks hpu hv
    exact ⟨⟨st', by rw [hp]; rfl, hD'⟩, hA', declPush_mode b m m₁ m' st hD f hC hpu,
      declPush_grow b m m₁ m' st hD hk5 f hC hpu hv32⟩
  by_cases hk234 : r2.headD 0 = 2 ∨ r2.headD 0 = 3 ∨ r2.headD 0 = 4
  · rw [applyDeclE.k_decl_kind.arm1 _ _ _ _ _ _ _ _ _ _ hk234]
    rcases h3 : tblGetE m₁ EID R_UNDEFINED_EXPR_INDEX f.value with e3 | w
    · -- a reject: the value's read misses
      rw [applyDeclE.k_expr_get.none]
      intro _ hk
      obtain ⟨rfl, hg, hne⟩ := hT.getE_rej m₁ EID st.exprs h3 hk
      have hpc' : ∀ cv', declCv? d = some cv' → parseCVD st cv' = pure (cvpOf b m f) := by
        intro cv' h'; rw [hdc] at h'; cases h'; exact hC.parse cv hcvR
      obtain ⟨s, hs⟩ := valueFail_run hR hks hk234 hpc' hne hg
      exact .inl ⟨_, hs, rfl⟩
    obtain ⟨hok3, rfl⟩ := tblGetE_ok h3
    rw [applyDeclE.k_expr_get.arm1, applyDeclE.j1]
    rcases h4 : callW p n "decl_push" _ m₁ with _ | ⟨r4, m₄⟩
    · rw [liftE_none, applyDeclE.k_decl_push.none]; exact fun _ hk => absurd (by simp) hk
    rw [liftE_some, applyDeclE.k_decl_push.arm1]
    obtain ⟨s4, rfl, -, hp4⟩ :=
      triple_of_callW (declPush_spec p hE n ⟨m₁, Locals.init []⟩ _ _ _ _ _ _ _ _) h4
    exact fin _ _ hp4 (fun _ => ⟨hok3, rfl⟩) (hT.read _ _ _ _ hok3).2
  · rw [applyDeclE.k_decl_kind.arm2 _ _ _ _ _ _ _ _ _ _ hk234, applyDeclE.j1]
    rcases h4 : callW p n "decl_push" _ m₁ with _ | ⟨r4, m₄⟩
    · rw [liftE_none, applyDeclE.k_decl_push.none]; exact fun _ hk => absurd (by simp) hk
    rw [liftE_some, applyDeclE.k_decl_push.arm1]
    obtain ⟨s4, rfl, -, hp4⟩ :=
      triple_of_callW (declPush_spec p hE n ⟨m₁, Locals.init []⟩ _ _ _ _ _ _ _ _) h4
    exact fin _ _ hp4 (fun h => absurd h hk234) (by decide)

/-! ## `apply_dline` -/

/-- The lookups of a declaration line's apply step: `apply_dline`, its record's fields, and the
`inductive` entries (the declaration functions are `IndApplyLookups.decl`). -/
structure DLineLookups (p : Prog) : Prop extends L.Front.Ind.IndLineLookups p where
  apply_dline : p.lookup "apply_dline" = some applyDLine
  dfields : DeclFieldLookups p

/-- **`apply_dline`'s unified model**: `rec_decl_line` (outside the verdict closure) lifted,
`apply_ind` and `apply_decl` by their unified models. -/
l_model applyDLine_specE (p : Prog) (hf : p.lookup "apply_dline" = some applyDLine)
  (hi : p.lookup "apply_ind" = some L.Front.Ind.applyInd) (hE : DeclLookups p)
  (hAL : L.Front.Ind.IndApplyLookups p) (hII : L.Front.Ind.IndInstallLookups p)
  fns [hf ↦ applyDLineE]
  specs [callW_spec p n "rec_decl_line", L.Front.Ind.applyInd_specE p hi hAL hII n,
    applyDecl_specE p hE n]
  grind [arena_grind] unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- What `apply_dline`'s error arms assume: `apply_ind`'s (`ApplyIndG`: the no-verdict closure,
the twin's name reads) and the scanner's `safety` and quotient-kind converses for the line's
record. -/
structure ApplyDLineG (p : Prog) (b : ByteArray) (st : StateD) (a : AState) (j : Word) (r : LineRec) :
    Prop where
  ind : L.Front.Ind.ApplyIndG p st a
  safe : (declLineN b.data j).pl ≠ 0 → ∀ d, r = .decl d → DeclSafeR d (declLineN b.data j)
  quot : (declLineN b.data j).pl ≠ 0 → ∀ d, r = .decl d → DeclQuotR d (declLineN b.data j)

/-- What a successful `apply_dline` from `m` gives at `m'`: con-ron's `applyLine` accepts the record
(the state `a` unchanged) at a related state, the arena kept, the mode kept, one record appended;
the line is not the first. -/
structure ApplyDLinePost (st : StateD) (a : AState) (r : LineRec) (first : Word) (m m' : Mem) : Prop where
  twin : ∃ st', (applyRecord st r).run a = .ok (.inl st', a) ∧ StateDR m' st'
  arena : ArenaD m' a
  mode : ModeOK m → ModeOK m'
  grow : DGrow m m'
  /-- The line is a declaration record. -/
  decl : ∃ d, r = .decl d
  /-- It is not the first line. -/
  notFirst : first = 0

/-- **`apply_dline` refines con-ron's `applyLine` on a declaration line, both outcomes**: the
record is con-leche's (`declLine_link`); as the first line it is misplaced, a reject (`applyLine`'s
`.invalid`); an inductive block is `apply_ind`'s (`applyInd_ref`), any other declaration
`apply_decl`'s (`applyDecl_ref`). -/
theorem applyDLine_ref {p : Prog} (hF : DeclFieldLookups p) (hDL : DeclLookups p)
    (hAL : L.Front.Ind.IndApplyLookups p) (hFI : L.Front.Ind.IndFieldLookups p)
    {b : ByteArray} (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (n : Nat) {m : Mem} {a : AState} {st : StateD}
    (hm : m.arr8 IN = b.data) (hA : ArenaD m a) (hD : StateDR m st) (hok : ConRon.Bridge.StateOK a)
    {j : USize} {r : LineRec} {e' : USize} (hloop : scanLineLoop b j true 0 0 .absent = .ok r e')
    (first : Word) :
    RefC (ApplyDLineG p b st a j.toUInt64 r) (applyDLineE p n m j.toUInt64 first)
      (fun x => ApplyDLinePost st a r first m x.2)
      (fun e => e.cls ≠ 0 → (∃ d, r = .decl d) ∧
        ((first = 0 ∧ VerdictClaimR (applyRecord st r) a e) ∨ (first ≠ 0 ∧ e.cls = 1))) := by
  cases n with
  | zero => simp only [applyDLineE, RefC_error]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [applyDLineE]
  rcases h1 : callW p n "rec_decl_line" [j.toUInt64] m with _ | ⟨r1, m₁⟩
  · rw [liftE_none, applyDLineE.k_rec_decl_line.none]; exact fun _ hk => absurd (by simp) hk
  rw [liftE_some]
  obtain ⟨s1, rfl, rfl, rfl⟩ :=
    triple_of_callW (recDeclLine_spec p hF b.data hsize (L.Scan.SlowOK.escOK p b.data hsize hFI.slow h64)
      n ⟨m, Locals.init []⟩ hm j.toUInt64) h1
  dsimp only
  generalize hf : declLineN b.data j.toUInt64 = f
  by_cases h0 : f.pl = 0
  · rw [applyDLineE.k_rec_decl_line.abort1 _ _ _ _ _ (by simpa [DFld.enc] using h0)]
    exact fun _ hk => absurd (by decide) hk
  have hX : DRecR b r f := by
    rw [← hf]; exact declLine_link b h64 hsize j true 0 0 .absent DFld.none r e' hloop trivial
      (by show (declLineN b.data j.toUInt64).pl ≠ 0; rw [hf]; exact h0)
  rcases r with _ | _ | _ | d | _ | _ <;> simp only [DRecR] at hX
  by_cases hf0 : first = 0
  rotate_left
  · rw [applyDLineE.k_rec_decl_line.abort2 _ _ _ _ _ (by simpa [DFld.enc] using h0) hf0]
    exact fun _ _ => ⟨⟨d, rfl⟩, .inr ⟨hf0, by decide⟩⟩
  by_cases h25 : f.pl = 25
  · rw [applyDLineE.k_rec_decl_line.arm1 _ _ _ _ _ (by simpa [DFld.enc] using h0) hf0
      (by simpa [DFld.enc] using h25)]
    cases d with
    | ind tys cts rcs =>
      obtain ⟨-, v, hv, e'', hscan⟩ := hX
      simp only [DFld.enc, List.headD_cons, List.tail_cons, hv]
      have hI := L.Front.Ind.applyInd_ref hAL hFI h64 hsize n hm hA hD hok hscan
      rcases h2 : L.Front.Ind.applyIndE p n m v.toUInt64 with e2 | ⟨z, m₂⟩
      · rw [h2] at hI; exact fun hG _ => ⟨⟨_, rfl⟩, .inl ⟨hf0, hI hG.ind⟩⟩
      rw [h2] at hI
      exact ⟨hI.twin, hI.arena, hI.mode, hI.grow, ⟨_, rfl⟩, hf0⟩
    | ax _ _ => exact absurd (hX.1.symm.trans h25) (by decide)
    | defn _ _ _ _ => exact absurd (hX.1.symm.trans h25) (by decide)
    | thm _ _ => exact absurd (hX.1.symm.trans h25) (by decide)
    | opaq _ _ _ => exact absurd (hX.1.symm.trans h25) (by decide)
    | quot _ _ => exact absurd (hX.1.symm.trans h25) (by decide)
  rw [applyDLineE.k_rec_decl_line.arm2 _ _ _ _ _ (by simpa [DFld.enc] using h0) hf0
    (by simpa [DFld.enc] using h25)]
  simp only [DFld.enc, List.headD_cons, List.tail_cons]
  have hR := applyDecl_ref hDL hsize n hm hA hD hX (by simpa [DFld.enc] using h25) (p := p) (a := a)
  rcases h2 : applyDeclE p n m f.pl f.name f.lps f.type f.value f.hk f.hn f.flag with e2 | ⟨z, m₂⟩
  · rw [h2] at hR
    exact fun hG _ => ⟨⟨d, rfl⟩, .inl ⟨hf0, hR ⟨hG.ind.nv,
      by rw [← hf]; exact hG.safe (by rw [hf]; exact h0) d rfl,
      by rw [← hf]; exact hG.quot (by rw [hf]; exact h0) d rfl⟩⟩⟩
  rw [h2] at hR
  exact ⟨hR.twin, hR.arena, hR.mode, hR.grow, ⟨d, rfl⟩, hf0⟩

end L.Front
