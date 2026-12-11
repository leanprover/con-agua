module

import ConAgua.Front.NatDecBigVal
import ConAgua.Front.UnescapeLink
import ConAgua.Arena.NatAdd
public import ConAgua.Scan.EscLink
import ConAgua.Scan.Utf8Link
public import ConAgua.Front.StateDR
public import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# `apply_expr` refines con-ron's `parseExprEntryD`

`applyExprW_refines`: if `apply_expr(pl, idx, a, c, d)`'s model succeeds on fields `f` that con-leche's
scanner relates to the expression record `r` (`ExprR`, `ExprIface.lean`), then
`parseExprEntryD st i r` succeeds and the memory after is related to its arena state by `ArenaD`
and to its parse state by `StateDR`.

The leaf interns (`sort`, `const`, `lit`, the level list) keep `DerR`: a leaf's range is `0`
(`bvarOfData` of its derived word), and the level-list table is outside the expression tiers.
These lemmas (`internSort_D`, `internConst_D`, `internLit_D`, `internLs_D`) are of the shape of
`DerRel.lean`'s `internBVar_D` and could move there.
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena ConLeche
open ConRon.Arena.Frontend
open ConLeche.Frontend
open L.Front.Fields (rdNatN NONE itemsN listN Fld)
open ConAgua.Front.FieldsLink
open L.Front.Unescape (strPutEscW)


namespace L.Front

/-! ## The leaf interns under `ArenaD` -/

section leaves
variable (m : Mem) (a : AState) (hA : ArenaD m a) (r : Word) (m' : Mem)
include hA

theorem internBVar_DF (u : Word) (hI : binternW m u = some (r, m')) :
    AM.ok (internE (.bvar u.toNat)) a ∧ ArenaD m' (AM.st (internE (.bvar u.toNat)) a) ∧
    AM.res (internE (.bvar u.toNat)) a = decE r ∧
    MemFrame [bvarSch.ra, tier1 bvarSch.ra, bvarSch.sa, tier1 bvarSch.sa] [bvarSch.ca, bvarSch.ca + 1] m m' := by
  obtain ⟨hok, hD, hres⟩ := internBVar_D m a hA u r m' hI
  have hI₂ := hI
  exact ⟨hok, hD, hres, consInternM_frame bvarCS_wf hI₂⟩

theorem internSort_D (u : Word) (hu : u.toNat < 2 ^ 32) (hI : sointernW m u = some (r, m')) :
    AM.ok (internE (.sort (decI u))) a ∧ ArenaD m' (AM.st (internE (.sort (decI u))) a) ∧
    AM.res (internE (.sort (decI u))) a = decI r ∧
    MemFrame [sortSch.ra, tier1 sortSch.ra, sortSch.sa, tier1 sortSch.sa, SOLP, tier1 SOLP] [sortSch.ca, sortSch.ca + 1] m m' := by
  obtain ⟨hok, hD', hres⟩ := L.Arena.internSort_D m a hA u r hu m' hI
  exact ⟨hok, hD', hres, sointernW_frame (hI := hI)⟩

theorem internConst_D (f x : Word) (hf : f.toNat < 2 ^ 32) (hx : x.toNat < 2 ^ 32)
    (hI : ceinternW m f x = some (r, m')) :
    AM.ok (internE (.const (decI f) (decI x))) a ∧
    ArenaD m' (AM.st (internE (.const (decI f) (decI x))) a) ∧
    AM.res (internE (.const (decI f) (decI x))) a = decI r ∧
    MemFrame [constSch.ra, tier1 constSch.ra, constSch.sa, tier1 constSch.sa, CLP, tier1 CLP] [constSch.ca, constSch.ca + 1] m m' := by
  obtain ⟨hok, hD', hres⟩ := L.Arena.internConst_D m a hA f x r hf hx m' hI
  exact ⟨hok, hD', hres, ceinternW_frame (hI := hI)⟩

theorem internLit_D (o l : Word) (hq : SliceOK m o l) (hn : Norm (vpool m) o.toNat l.toNat)
    (hq0 : m.flag = 0 → o.toNat < 2 ^ 40) (hI : internW m o l = some (r, m')) :
    AM.ok (internE (.lit (.natVal (pv (vpool m) o.toNat l.toNat)))) a ∧
    ArenaD m' (AM.st (internE (.lit (.natVal (pv (vpool m) o.toNat l.toNat)))) a) ∧
    AM.res (internE (.lit (.natVal (pv (vpool m) o.toNat l.toNat)))) a = decE r ∧
    MemFrame [litSch.ra, tier1 litSch.ra, litSch.sa, tier1 litSch.sa] [litSch.ca, litSch.ca + 1] m m' := by
  obtain ⟨hR, hD⟩ := hA
  obtain ⟨hok, hX, hres⟩ := intern_correct m a hR.lit o l hq hn hq0 _ _ hI
  have hI₂ := hI
  have hfr := consInternM_frame litCS_wf hI₂
  have hcs := AM.proto_cases litLens _ _ _ _ _ _ _ a (internE_lit_run _ a) hok
  have hR₁ := hR.lift_lit _ _ _ _ hX hfr
    (AM.st_proto litLens _ _ _ _ _ _ _ a (internE_lit_run _ a) hok)
  have hD₁ : DerR m' a := DerR.frameM _ _ m m' hfr (by simp [tier1, ConsSch.wset, litCS, litCSk, REC, SLOT]) a hD
  refine ⟨hok, ⟨hR₁, ?_⟩, hres, hfr⟩
  rcases hcs with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> rw [h]
  · exact hD₁
  · exact ⟨hD₁.bvar, hD₁.fvar, hD₁.sort, hD₁.const,
      ⟨derT_push hD₁.lit.1 _ _ _ ⟨L.Arena.bvar_derLit _ _, fvar_derLit _ _, lp_derLit _ _⟩, hD₁.lit.2⟩, hD₁.app, hD₁.lam, hD₁.forallE,
      hD₁.letE, hD₁.proj⟩
  · exact ⟨hD₁.bvar, hD₁.fvar, hD₁.sort, hD₁.const,
      ⟨hD₁.lit.1, derT_push hD₁.lit.2 _ _ _ ⟨L.Arena.bvar_derLit _ _, fvar_derLit _ _, lp_derLit _ _⟩⟩, hD₁.app, hD₁.lam, hD₁.forallE,
      hD₁.letE, hD₁.proj⟩

theorem internLitStr_D (o l : Word) (hq : SliceOK m o l) (s : String)
    (hk : sliceL (vpool m) o.toNat l.toNat = strWords s) (hq0 : m.flag = 0 → o.toNat < 2 ^ 40)
    (hI : internWStr m o l = some (r, m')) :
    AM.ok (internE (.lit (.strVal s))) a ∧
    ArenaD m' (AM.st (internE (.lit (.strVal s))) a) ∧
    AM.res (internE (.lit (.strVal s))) a = decE r ∧
    MemFrame [litSch.ra, tier1 litSch.ra, litSch.sa, tier1 litSch.sa] [litSch.ca, litSch.ca + 1] m m' := by
  obtain ⟨hR, hD⟩ := hA
  obtain ⟨hok, hX, hres⟩ := internStr_correct m a hR.lit o l hq s hk hq0 _ _ hI
  have hI₂ := hI
  have hfr := consInternM_frame litStrCS_wf hI₂
  have hcs := AM.proto_cases litLens _ _ _ _ _ _ _ a (internE_lit_run _ a) hok
  have hR₁ := hR.lift_lit _ _ _ _ hX hfr
    (AM.st_proto litLens _ _ _ _ _ _ _ a (internE_lit_run _ a) hok)
  have hD₁ : DerR m' a := DerR.frameM _ _ m m' hfr (by simp [tier1, ConsSch.wset, litStrCS, litCSk, REC, SLOT]) a hD
  refine ⟨hok, ⟨hR₁, ?_⟩, hres, hfr⟩
  rcases hcs with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> rw [h]
  · exact hD₁
  · exact ⟨hD₁.bvar, hD₁.fvar, hD₁.sort, hD₁.const,
      ⟨derT_push hD₁.lit.1 _ _ _ ⟨L.Arena.bvar_derLit _ _, fvar_derLit _ _, lp_derLit _ _⟩, hD₁.lit.2⟩, hD₁.app, hD₁.lam, hD₁.forallE,
      hD₁.letE, hD₁.proj⟩
  · exact ⟨hD₁.bvar, hD₁.fvar, hD₁.sort, hD₁.const,
      ⟨hD₁.lit.1, derT_push hD₁.lit.2 _ _ _ ⟨L.Arena.bvar_derLit _ _, fvar_derLit _ _, lp_derLit _ _⟩⟩, hD₁.app, hD₁.lam, hD₁.forallE,
      hD₁.letE, hD₁.proj⟩

theorem internLitBytes_D (o l : Word) (hq : SliceOK m o l) (bs : ByteArray)
    (hk : sliceL (vpool m) o.toNat l.toNat = bytesWords bs) (hq0 : m.flag = 0 → o.toNat < 2 ^ 40)
    (hI : internWBytes m o l = some (r, m')) :
    AM.ok (internE (.lit (.byteArrayVal bs))) a ∧
    ArenaD m' (AM.st (internE (.lit (.byteArrayVal bs))) a) ∧
    AM.res (internE (.lit (.byteArrayVal bs))) a = decE r ∧
    MemFrame [litSch.ra, tier1 litSch.ra, litSch.sa, tier1 litSch.sa] [litSch.ca, litSch.ca + 1] m m' := by
  obtain ⟨hR, hD⟩ := hA
  obtain ⟨hok, hX, hres⟩ := internBytes_correct m a hR.lit o l hq bs hk hq0 _ _ hI
  have hI₂ := hI
  have hfr := consInternM_frame litBytesCS_wf hI₂
  have hcs := AM.proto_cases litLens _ _ _ _ _ _ _ a (internE_lit_run _ a) hok
  have hR₁ := hR.lift_lit _ _ _ _ hX hfr
    (AM.st_proto litLens _ _ _ _ _ _ _ a (internE_lit_run _ a) hok)
  have hD₁ : DerR m' a := DerR.frameM _ _ m m' hfr (by simp [tier1, ConsSch.wset, litBytesCS, litCSk, REC, SLOT]) a hD
  refine ⟨hok, ⟨hR₁, ?_⟩, hres, hfr⟩
  rcases hcs with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> rw [h]
  · exact hD₁
  · exact ⟨hD₁.bvar, hD₁.fvar, hD₁.sort, hD₁.const,
      ⟨derT_push hD₁.lit.1 _ _ _ ⟨L.Arena.bvar_derLit _ _, fvar_derLit _ _, lp_derLit _ _⟩, hD₁.lit.2⟩, hD₁.app, hD₁.lam, hD₁.forallE,
      hD₁.letE, hD₁.proj⟩
  · exact ⟨hD₁.bvar, hD₁.fvar, hD₁.sort, hD₁.const,
      ⟨hD₁.lit.1, derT_push hD₁.lit.2 _ _ _ ⟨L.Arena.bvar_derLit _ _, fvar_derLit _ _, lp_derLit _ _⟩⟩, hD₁.app, hD₁.lam, hD₁.forallE,
      hD₁.letE, hD₁.proj⟩

theorem internLs_D (o l : Word) (hq : SliceOK m o l) (us : List LIdx)
    (hk : sliceL (vpool m) o.toNat l.toNat = lsWords us) (hq0 : m.flag = 0 → o.toNat < 2 ^ 40)
    (hI : lsinternW m o l = some (r, m')) :
    AM.ok (internLsNode us) a ∧ ArenaD m' (AM.st (internLsNode us) a) ∧
    AM.res (internLsNode us) a = decI r ∧
    MemFrame [lsSch.ra, tier1 lsSch.ra, lsSch.sa, tier1 lsSch.sa, LSHP, tier1 LSHP] [lsSch.ca, lsSch.ca + 1] m m' := by
  obtain ⟨hR, hD⟩ := hA
  obtain ⟨hok, hX, hres⟩ := lsintern_correct m a hR.lit.1 hR.ls o l hq us hk hq0 _ _ hI
  have hLp := lsintern_hp m a hR.lit.1 hR.ls o l hq us hk hq0 hR.lsHp (lsOrW_ok m a hR o l hq us hk) _ _ hI
  have hfr := (lsinternW_frame (hI := hI))
  have hst := AM.st_proto lsLens _ _ _ _ _ _ _ a (internLsNode_run us a) hok
  exact ⟨hok, ⟨hR.lift_ls _ _ _ _ ⟨hX, hLp⟩ hfr hst, derR_lss _ (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => ⟨rfl, rfl⟩) hst (DerR.frameT hfr (by tapart) hD)⟩, hres, hfr⟩

end leaves

/-! ## Frames: nothing at or above array 64 changes -/

/-- No word array outside the store tier (`lowTierArrs`: both tiers of the arrays below `64`) and
no `CTL` word at or above `64` (the id tables) changes. -/
def Above64 (m m' : Mem) : Prop :=
  MemFrame lowTierArrs ((List.range 64).map UInt64.ofNat) m m'

theorem Above64.trans {m₁ m₂ m₃ : Mem} (h₁ : Above64 m₁ m₂) (h₂ : Above64 m₂ m₃) : Above64 m₁ m₃ :=
  MemFrame.trans h₁ h₂

theorem MemFrame.above {A : List TieredArray} {C : List Word} {m m' : Mem} (hf : MemFrame A C m m')
    (hA : ∀ b ∈ A, InStoreTier b) (hC : ∀ x ∈ C, x.toNat < 64 := by tctl) : Above64 m m' :=
  hf.mono (fun b hb => low_tier_mem b (hA b hb))
    (fun x hx => by
      have := hC x hx
      simp only [List.mem_map, List.mem_range]
      exact ⟨x.toNat, this, by simp⟩)

theorem not_low_tier (b : TieredArray) (h : InHigh b) : b ∉ lowTierArrs := fun hm =>
  h.not_storeTier (storeTier_of_mem hm)

theorem StateDR.above {m m' : Mem} {st : StateD} (h : StateDR m st) (hf : Above64 m m') :
    StateDR m' st :=
  h.frame hf (not_low_tier _ (by decide)) (not_low_tier _ (by decide))
    (not_low_tier _ (by decide)) (not_low_tier _ (by decide)) (not_low_tier _ (by decide))
    (fun x hx h => by
      simp only [idArrs, List.mem_cons, List.not_mem_nil, or_false] at h
      refine InHigh.not_storeTier ?_ (storeTier_of_mem hx)
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (fun x hx => by
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      intro h
      have h2 : (UInt64.ofNat n).toNat < 64 := by
        rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; exact hn
      simp only [idCtl, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h <;> rw [h] at h2 <;> simp at h2)

theorem mkK_above (A : ArrId) (hA : A < 64) (hC : A ≠ CTL) (c s d r : Word) (m m' : Mem)
    (x : Option (Word × Mem)) (hx : ∀ r₁ m₁, x = some (r₁, m₁) → Above64 m m₁)
    (h : mkK A c s d x = some (r, m')) : Above64 m m' := by
  match x, hx, h with
  | some (r₁, m₁), hx, h =>
    rw [mkK_some] at h
    split at h
    · cases h
    · rename_i m₂ hP
      cases h
      exact (hx _ _ rfl).trans (MemFrame.above (derPutW_frame A hC _ _ _ _ _ _ hP)
        (fun b hb => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact InStoreTier.of_lt hA
          · exact InStoreTier.of_tier1 hA))

theorem mkAppW_above {m m' : Mem} {f x r : Word} (h : mkAppW m f x = some (r, m')) : Above64 m m' := by
  unfold mkAppW at h; split at h; · cases h
  exact mkK_above ADER (by decide) (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx => by
    exact MemFrame.above (consInternM_frame appCS_wf hx) (by simp [tier1, ConsSch.wset, appCS, AREC, ASLOT])) h
theorem mkLamW_above {m m' : Mem} {f x r : Word} (h : mkLamW m f x = some (r, m')) : Above64 m m' := by
  unfold mkLamW at h; split at h; · cases h
  exact mkK_above LADER (by decide) (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx => by
    exact MemFrame.above (consInternM_frame lamCS_wf hx) (by simp [tier1, ConsSch.wset, lamCS, LAREC, LASLOT])) h
theorem mkForallW_above {m m' : Mem} {f x r : Word} (h : mkForallW m f x = some (r, m')) :
    Above64 m m' := by
  unfold mkForallW at h; split at h; · cases h
  exact mkK_above FADER (by decide) (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx => by
    exact MemFrame.above (consInternM_frame forallCS_wf hx)
      (by simp [tier1, ConsSch.wset, forallCS, FAREC, FASLOT])) h
theorem mkLetW_above {m m' : Mem} {t v x r : Word} (h : mkLetW m t v x = some (r, m')) :
    Above64 m m' := by
  unfold mkLetW at h; split at h; · cases h
  exact mkK_above LEDER (by decide) (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx => by
    exact MemFrame.above (consInternM_frame letCS_wf hx) (by simp [tier1, ConsSch.wset, letCS, LEREC, LESLOT])) h
theorem mkProjW_above {m m' : Mem} {n i e r : Word} (h : mkProjW m n i e = some (r, m')) :
    Above64 m m' := by
  unfold mkProjW at h; split at h; · cases h
  exact mkK_above PJDER (by decide) (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx => by
    exact MemFrame.above (consInternM_frame projCS_wf hx) (by simp [tier1, ConsSch.wset, projCS, PJREC, PJSLOT])) h

theorem mkK_mode (A : ArrId) (hC : A ≠ CTL) (c s d r : Word) (m m' : Mem)
    (x : Option (Word × Mem)) (hx : ∀ r₁ m₁, x = some (r₁, m₁) → ModeOK m → ModeOK m₁)
    (h : mkK A c s d x = some (r, m')) (hmo : ModeOK m) : ModeOK m' := by
  match x, hx, h with
  | some (r₁, m₁), hx, h =>
    rw [mkK_some] at h
    split at h
    · cases h
    · rename_i m₂ hP
      cases h
      exact MemFrame.modeOK (derPutW_frame A hC _ _ _ _ _ _ hP) (by simp) (by simp) (hx _ _ rfl hmo)

theorem mkAppW_mode {m m' : Mem} {f x r : Word} (h : mkAppW m f x = some (r, m')) (hmo : ModeOK m) :
    ModeOK m' := by
  unfold mkAppW at h; split at h; · cases h
  exact mkK_mode ADER (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx =>
    MemFrame.modeOK (consInternM_frame appCS_wf hx) (by decide) (by decide)) h hmo
theorem mkLamW_mode {m m' : Mem} {f x r : Word} (h : mkLamW m f x = some (r, m')) (hmo : ModeOK m) :
    ModeOK m' := by
  unfold mkLamW at h; split at h; · cases h
  exact mkK_mode LADER (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx =>
    MemFrame.modeOK (consInternM_frame lamCS_wf hx) (by decide) (by decide)) h hmo
theorem mkForallW_mode {m m' : Mem} {f x r : Word} (h : mkForallW m f x = some (r, m'))
    (hmo : ModeOK m) : ModeOK m' := by
  unfold mkForallW at h; split at h; · cases h
  exact mkK_mode FADER (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx =>
    MemFrame.modeOK (consInternM_frame forallCS_wf hx) (by decide) (by decide)) h hmo
theorem mkLetW_mode {m m' : Mem} {t v x r : Word} (h : mkLetW m t v x = some (r, m'))
    (hmo : ModeOK m) : ModeOK m' := by
  unfold mkLetW at h; split at h; · cases h
  exact mkK_mode LEDER (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx =>
    MemFrame.modeOK (consInternM_frame letCS_wf hx) (by decide) (by decide)) h hmo
theorem mkProjW_mode {m m' : Mem} {n i e r : Word} (h : mkProjW m n i e = some (r, m'))
    (hmo : ModeOK m) : ModeOK m' := by
  unfold mkProjW at h; split at h; · cases h
  exact mkK_mode PJDER (by decide) _ _ _ _ _ _ _ (fun r₁ m₁ hx =>
    MemFrame.modeOK (consInternM_frame projCS_wf hx) (by decide) (by decide)) h hmo

/-! ## The twin's node -/

/-- The node `parseExprEntryD` interns for a record (its `match`). -/
def exprOp (st : StateD) : ExprRec → AM EIdx
  | .bvar k => internE (.bvar k)
  | .sort u => do internE (.sort (← st.level u))
  | .const n us => do
    let nm ← st.name n
    let ls ← us.mapM st.level
    let lsh ← internLsNode ls
    internE (.const nm lsh)
  | .app f a => do internE (.app (← st.expr f) (← st.expr a))
  | .lam _ _ ty bd => do internE (.lam (← st.expr ty) (← st.expr bd))
  | .forallE _ _ ty bd => do internE (.forallE (← st.expr ty) (← st.expr bd))
  | .letE _ ty vl bd _ => do internE (.letE (← st.expr ty) (← st.expr vl) (← st.expr bd))
  | .proj tn ix s => do internE (.proj (← st.name tn) ix (← st.expr s))
  | .natVal n => internE (.lit (.natVal n))
  | .strVal s => internE (.lit (.strVal s))
  | .byteArrayVal b => internE (.lit (.byteArrayVal b))

theorem parseExprEntryD_eq (st : StateD) (i : Nat) (r : ExprRec) :
    parseExprEntryD st i r = (st.freshExpr i >>= fun _ => exprOp st r >>= fun e =>
      pure { st with exprs := st.exprs.insert i e }) := by
  cases r <;> simp only [parseExprEntryD, exprOp, bind_assoc]

/-- The node of `r` interned at the handle `w`, from `a`, with `ArenaD` and the tables after. -/
def NodeOK (st : StateD) (r : ExprRec) (a : AState) (m₁ : Mem) (w : Word) : Prop :=
  AM.ok (exprOp st r) a ∧ ArenaD m₁ (AM.st (exprOp st r) a) ∧ AM.res (exprOp st r) a = decI w ∧
    StateDR m₁ st ∧ ModeOK m₁

/-- A bound table entry: the table's value, a 32-bit handle, and the id is not `NONE`. -/
theorem tbl_read {k : IdxKind} {m : Mem} {b : ArrId} {t : IdTable (Idx k)} (h : TblR m b t)
    (i : Word) (hok : tblOK m b i = true) :
    t.get? i.toNat = some (decI (tblW m b i)) ∧ (tblW m b i).toNat < 2 ^ 32 ∧ i ≠ NONE := by
  obtain ⟨h1, h2⟩ := h.read _ _ _ _ hok
  exact ⟨h1, h2, tblOK_ne_tomb i hok⟩

theorem itemR_eq {x : Word} {n : Nat} (h : ItemR x n) (hx : x ≠ NONE) : n = x.toNat := (h hx).symm

/-! ## `hex_pack` -/

/-- A lowercase hexadecimal digit's value, as `hexDigitValue?` gives it. -/
def hdv (c : UInt8) : Nat := (hexDigitValue? c).getD 0

theorem hexD_hdv (c : UInt8) (h : L.Scan.Esc.HexN c.toNat) :
    hexD c.toUInt64 = UInt64.ofNat (hdv c) ∧ hdv c < 16 := by
  revert h
  exact ConAgua.Scan.u8_all (P := fun c => L.Scan.Esc.HexN c.toNat →
    hexD c.toUInt64 = UInt64.ofNat (hdv c) ∧ hdv c < 16) (by decide +kernel) c

theorem pack_word (x y : UInt8) (hx : L.Scan.Esc.HexN x.toNat) (hy : L.Scan.Esc.HexN y.toNat) :
    (hexD x.toUInt64 <<< (4 : Word)) + hexD y.toUInt64 =
      (UInt8.ofNat (16 * hdv x + hdv y)).toUInt64 := by
  obtain ⟨e1, h1⟩ := hexD_hdv x hx
  obtain ⟨e2, h2⟩ := hexD_hdv y hy
  rw [e1, e2]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat, UInt8.toNat_toUInt64,
    UInt8.toNat_ofNat]
  simp [Nat.shiftLeft_eq]
  omega

/-- The bytes the pairs of a digit list denote (`hexPairs?`'s, `hdv` of each digit). -/
def packL : List UInt8 → List UInt8
  | a :: b :: rest => UInt8.ofNat (16 * hdv a + hdv b) :: packL rest
  | _ => []

theorem drop_cons2 (cs : ByteArray) (i : Nat) (h : i + 1 < cs.size) :
    cs.data.toList.drop i = cs[i] :: cs[i + 1] :: cs.data.toList.drop (i + 2) := by
  rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
  simp [ByteArray.getElem_eq_getElem_data]

/-- What `hexPairs?` computes. -/
theorem hexPairs?_list (cs : ByteArray) : ∀ (i : Nat) (r out : ByteArray),
    hexPairs? cs i r = some out →
    out.data.toList = r.data.toList ++ packL (cs.data.toList.drop i) ∧
    (∀ x ∈ cs.data.toList.drop i, L.Scan.Esc.HexN x.toNat) ∧ (cs.size - i) % 2 = 0 := by
  intro i r out
  fun_induction hexPairs? cs i r with
  | case1 i r h hi' lo hlo hhi ih =>
    intro hout
    obtain ⟨hl, hall, hev⟩ := ih hout
    have h1 := (L.Scan.Esc.hexDigitValue?_isSome cs[i]).mp (by rw [hhi]; rfl)
    have h2 := (L.Scan.Esc.hexDigitValue?_isSome cs[i+1]).mp (by rw [hlo]; rfl)
    rw [drop_cons2 cs i h]
    refine ⟨?_, ?_, by omega⟩
    · rw [hl]; simp [packL, hdv, hhi, hlo, ByteArray.push]
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact h1
      · exact h2
      · exact hall x hx
  | case2 => intro h; cases h
  | case3 => intro h; cases h
  | case4 i r h h' =>
    intro hout
    simp only [Option.some.injEq] at hout; subst hout
    have : cs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [this, packL]; omega

/-- `hex_pack`'s bytes over the words of the digits. -/
def packWL : List Word → List Word
  | a :: b :: rest => ((hexD a <<< (4 : Word)) + hexD b) :: packWL rest
  | _ => []

theorem packWL_snoc : ∀ (xs : List Word) (a b : Word), xs.length % 2 = 0 →
    packWL (xs ++ [a, b]) = packWL xs ++ [(hexD a <<< (4 : Word)) + hexD b]
  | [], a, b, _ => rfl
  | [_], a, b, h => by simp at h
  | x :: y :: rest, a, b, h => by
    simp only [List.cons_append, packWL]
    rw [packWL_snoc rest a b (by simp at h; omega)]

theorem packWL_bytes : ∀ (cs : List UInt8), (∀ x ∈ cs, L.Scan.Esc.HexN x.toNat) →
    packWL (cs.map UInt8.toUInt64) = (packL cs).map UInt8.toUInt64
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    simp only [List.map_cons, packWL, packL]
    rw [pack_word a b (h a (by simp)) (h b (by simp)),
      packWL_bytes rest (fun x hx => h x (by simp [hx]))]

theorem sliceL_congr' {p p' : Array Word} {o l : Nat} (h : ∀ t < l, p[o + t]? = p'[o + t]?) :
    sliceL p o l = sliceL p' o l := by
  simp only [sliceL]; congr 1; funext k; rw [h k k.2]

theorem sliceL_snoc' (p : Array Word) (o l : Nat) :
    sliceL p o (l + 1) = sliceL p o l ++ [p[o + l]?.getD 0] := by
  simp only [sliceL, List.ofFn_succ_last, Fin.val_last, Fin.val_castSucc]

/-- **`hex_pack`'s loop on a slice at the top**: the slice `(T, l)` of a pool grown from `m`
(`T` is `m`'s top), its pairs packed from the digit `i` on, writes only above `T`, and the first
`l / 2` words are `packWL` of the digits. -/
theorem packW_loop (m m₀ : Mem) (hok : PoolOK m) (hg₀ : Grows m m₀) (l : Word)
    (hsl : m.top.toNat + l.toNat ≤ m₀.top.toNat) :
    ∀ (d : Nat) (i : Word) (mi : Mem), d = l.toNat - i.toNat → i.toNat % 2 = 0 →
      i.toNat ≤ l.toNat → Grows m mi → PFrame m₀ mi →
      sliceL (vpool mi) m.top.toNat (i.toNat / 2) = packWL (sliceL (vpool m₀) m.top.toNat i.toNat) →
      (∀ k, i.toNat ≤ k → k < l.toNat →
        (vpool mi)[m.top.toNat + k]?.getD 0 = (vpool m₀)[m.top.toNat + k]?.getD 0) →
      Grows m (packW mi m.top l i) ∧ PFrame m₀ (packW mi m.top l i) ∧
      sliceL (vpool (packW mi m.top l i)) m.top.toNat (l.toNat / 2) =
        packWL (sliceL (vpool m₀) m.top.toNat (2 * (l.toNat / 2))) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro i mi hd hev hil hgi hfi hS hR
  have h41 := hok.top41
  obtain ⟨hT0, h41', hin0⟩ := Grows.same_tier hok hg₀
  have hl := l.toNat_lt
  by_cases hc : i < l ∧ i + 1 < l
  · have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; have := UInt64.lt_iff_toNat_lt.mp hc.1; omega
    have hlt : i.toNat + 1 < l.toNat := by rw [← hi1]; exact UInt64.lt_iff_toNat_lt.mp hc.2
    have hi2 : (i + 2).toNat = i.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
    -- the two digits read
    have hA : (m.top + i).toNat = m.top.toNat + i.toNat := by rw [UInt64.toNat_add]; omega
    have hB : (m.top + i + 1).toNat = m.top.toNat + i.toNat + 1 := by
      rw [UInt64.toNat_add, hA]; simp; omega
    have rA : prd mi (m.top + i) = (vpool m₀)[m.top.toNat + i.toNat]?.getD 0 := by
      rw [← vpool_getD mi _ (by omega), hA, hR _ (Nat.le_refl _) (by omega)]
    have rB : prd mi (m.top + i + 1) = (vpool m₀)[m.top.toNat + (i.toNat + 1)]?.getD 0 := by
      rw [← vpool_getD mi _ (by omega), hB, Nat.add_assoc, hR _ (by omega) (by omega)]
    -- the write
    have hsz : (mi.arr64 (tierA POOL (m.top >>> 40))).size = (m₀.arr64 (tierA POOL (m.top >>> 40))).size :=
      PFrame.tsize _ hfi
    have hidx : ((m.top &&& (1099511627775 : Word)) + (i >>> (1 : Word))).toNat =
        m.top.toNat % 2 ^ 40 + i.toNat / 2 := by
      rw [UInt64.toNat_add, tag_idx_toNat, UInt64.toNat_shiftRight]
      simp [Nat.shiftRight_eq_div_pow]; omega
    have e0 := tag_tier_toNat m₀.top
    have eT := tag_tier_toNat m.top
    rw [hT0] at e0
    obtain ⟨hgi', hv⟩ := Grows.poke hok hgi _
      ((hexD (prd mi (m.top + i)) <<< (4 : Word)) + hexD (prd mi (m.top + i + 1))) (i.toNat / 2)
      hidx (by rw [hidx, hsz]; omega)
    have hpk : packW mi m.top l i = packW (mi.set64 (tierA POOL (m.top >>> 40))
        ((m.top &&& (1099511627775 : Word)) + (i >>> (1 : Word)))
        ((hexD (prd mi (m.top + i)) <<< (4 : Word)) + hexD (prd mi (m.top + i + 1)))) m.top l (i + 2) := by
      rw [packW, ite_eq_left hc]
    rw [hpk]
    refine ih (l.toNat - (i + 2).toNat) (by omega) (i + 2) _ rfl (by omega) (by omega) hgi'
      (PFrame.set64 _ _ _ hfi) ?_ ?_
    · rw [hv, hi2, show (i.toNat + 2) / 2 = i.toNat / 2 + 1 by omega, sliceL_snoc',
        show sliceL (vpool m₀) m.top.toNat (i.toNat + 2) =
          sliceL (vpool m₀) m.top.toNat i.toNat ++
            [(vpool m₀)[m.top.toNat + i.toNat]?.getD 0, (vpool m₀)[m.top.toNat + (i.toNat + 1)]?.getD 0] by
          rw [show i.toNat + 2 = i.toNat + 1 + 1 by omega, sliceL_snoc', sliceL_snoc', List.append_assoc]; rfl,
        packWL_snoc _ _ _ (by rw [sliceL_length]; exact hev), ← hS, rA, rB]
      congr 1
      · apply sliceL_congr'
        intro t ht
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        rw [ite_eq_right (by omega)]
      · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, vpool_size]
        rw [if_pos trivial, ite_eq_left (by omega)]; rfl
    · intro k hk1 hk2
      rw [hv]
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      rw [ite_eq_right (by omega)]
      exact hR k (by omega) hk2
  · rw [packW, ite_eq_right hc]
    have hend : i.toNat = 2 * (l.toNat / 2) := by
      by_cases h0 : i < l
      · have h1 : ¬ i + 1 < l := fun h => hc ⟨h0, h⟩
        have := UInt64.lt_iff_toNat_lt.mp h0
        have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
        rw [UInt64.lt_iff_toNat_lt, hi1] at h1
        omega
      · rw [UInt64.lt_iff_toNat_lt] at h0; omega
    refine ⟨hgi, hfi, ?_⟩
    rw [← hend, ← hS, show l.toNat / 2 = i.toNat / 2 by omega]

/-- **`hex_pack` after `str_put_esc`**: on the slice `(T, l)` at `m`'s top holding the UTF-8 bytes
`cs` of a string whose pairs `hexPairs?` reads as `bs`, the pool grows from `m`, and the slice
`(T, l / 2)` holds `bs`. -/
theorem hexPack_link (m m₀ : Mem) (hok : PoolOK m) (hg₀ : Grows m m₀) (l : Word)
    (hsl : SliceOK m₀ m.top l) (cs bs : ByteArray)
    (hk : sliceL (vpool m₀) m.top.toNat l.toNat = bytesWords cs) (r : ByteArray) (hr : r.size = 0)
    (hp : hexPairs? cs 0 r = some bs) :
    Grows m ((packW m₀ m.top l 0).set64 CTL 0 (m.top + (l >>> (1 : Word)))) ∧
    SliceOK ((packW m₀ m.top l 0).set64 CTL 0 (m.top + (l >>> (1 : Word)))) m.top (l >>> (1 : Word)) ∧
    sliceL (vpool ((packW m₀ m.top l 0).set64 CTL 0 (m.top + (l >>> (1 : Word))))) m.top.toNat
      (l >>> (1 : Word)).toNat = bytesWords bs := by
  have h41 := hok.top41
  have hsz : l.toNat = cs.size := by
    have := congrArg List.length hk; rwa [sliceL_length, bytesWords_length] at this
  obtain ⟨hlist, hhex, hev⟩ := hexPairs?_list cs 0 r bs hp
  have hr0 : r.data.toList = [] := by
    have : r.data.size = 0 := hr; simp [Array.toList_eq_nil_iff, ← Array.size_eq_zero_iff, this]
  have hsl1 := hsl.le
  obtain ⟨hg', hf', hS'⟩ := packW_loop m m₀ hok hg₀ l hsl1 (l.toNat - (0 : Word).toNat) 0 m₀ rfl
    (by simp) (by simp) hg₀ (PFrame.refl _) (by simp [sliceL, packWL]) (fun _ _ _ => rfl)
  have hl1 : (l >>> (1 : Word)).toNat = l.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hv : (m.top + (l >>> (1 : Word))).toNat = m.top.toNat + l.toNat / 2 := by
    rw [UInt64.toNat_add, hl1]; have := l.toNat_lt; omega
  have hgr := Grows.reset hok hg₀ hf' hg'.agree (m.top + (l >>> (1 : Word))) (by omega) (by omega)
  have hctl : 0 < ((packW m₀ m.top l 0).arr64 CTL).size := by
    rw [hf'.ctl]; exact (hok.grows hg₀).ctl
  have htop := Mem.top_set64 (packW m₀ m.top l 0) (m.top + (l >>> (1 : Word))) hctl
  refine ⟨hgr, SliceOK.fresh hgr htop, ?_⟩
  rw [vpool_ctl, hl1, hS', show 2 * (l.toNat / 2) = l.toNat by omega, hk]
  have hb : bs.data.toList = packL cs.data.toList := by simpa [hr0] using hlist
  simp only [bytesWords, hb]
  exact packWL_bytes _ (by simpa using hhex)


section node
variable (b : ByteArray) (m m₁ : Mem) (hm : m.arr8 IN = b.data) (a : AState) (st : StateD)
  (hA : ArenaD m a) (hD : StateDR m st) (hmode : ModeOK m) (w : Word)
include hA hD hmode

theorem node_bvar (k : Nat) (x y z : Word) (hx : ItemR x k) (hI : nodeW b.data m 8 x y z = some (w, m₁)) :
    NodeOK st (.bvar k) a m₁ w := by
  simp only [nodeW, ↓reduceIte] at hI
  split at hI
  · cases hI
  rename_i hn
  rw [itemR_eq hx hn]
  obtain ⟨h1, h2, h3, hf⟩ := internBVar_DF m a hA w m₁ x hI
  exact ⟨h1, h2, h3, hD.above (MemFrame.above hf (by simp [tier1, bvarSch, BREC, BSLOT])),
    MemFrame.modeOK hf (by decide) (by decide) hmode⟩

theorem node_sort (u : Nat) (x y z : Word) (hx : ItemR x u) (hI : nodeW b.data m 9 x y z = some (w, m₁)) :
    NodeOK st (.sort u) a m₁ w := by
  simp only [nodeW, show (9 : Word) ≠ 8 by decide, ↓reduceIte] at hI
  by_cases hok : tblOK m LID x = true
  · simp only [hok, not_true_eq_false, ↓reduceIte] at hI
    obtain ⟨hg, hw, hn⟩ := tbl_read hD.levels x hok
    rw [itemR_eq hx hn]
    have hop : exprOp st (.sort x.toNat) = internE (.sort (decI (tblW m LID x))) := by
      simp [exprOp, StateD.level, hg]
    obtain ⟨h1, h2, h3, hf⟩ := internSort_D m a hA w m₁ _ hw hI
    unfold NodeOK; rw [hop]
    exact ⟨h1, h2, h3, hD.above (MemFrame.above hf (by simp [tier1, sortSch, SOREC, SOSLOT, SOLP])),
      MemFrame.modeOK hf (by decide) (by decide) hmode⟩
  · simp [hok] at hI

omit hA hD hmode in
/-- `node_bin`'s generated join after the constructor call passes its result on. -/
theorem binW_k (o : Option (Word × Mem)) : binW.k_mk_app o = o := by
  cases o with
  | none => rfl
  | some v => obtain ⟨_, _⟩ := v; rfl

theorem node_bin (k : Word) (hk : k = 10 ∨ k = 11 ∨ k = 12) (x y z : Word) (nm : Nat)
    (bi : BinderInfoRec) (p q : Nat) (hx : ItemR x p) (hy : ItemR y q) (r : ExprRec)
    (hr : r = if k = 10 then ExprRec.app p q else if k = 11 then ExprRec.lam nm bi p q
      else ExprRec.forallE nm bi p q)
    (hI : nodeW b.data m k x y z = some (w, m₁)) : NodeOK st r a m₁ w := by
  have hk8 : k ≠ 8 := by rcases hk with rfl | rfl | rfl <;> decide
  have hk9 : k ≠ 9 := by rcases hk with rfl | rfl | rfl <;> decide
  simp only [nodeW, hk8, hk9, hk, ↓reduceIte, binW] at hI
  by_cases hok : tblOK m EID x = true ∧ tblOK m EID y = true
  · simp only [hok.1, hok.2, not_true_eq_false, ↓reduceIte] at hI
    obtain ⟨hgx, hwx, hnx⟩ := tbl_read hD.exprs x hok.1
    obtain ⟨hgy, hwy, hny⟩ := tbl_read hD.exprs y hok.2
    rw [itemR_eq hx hnx, itemR_eq hy hny] at hr
    rcases hk with rfl | rfl | rfl
    · simp only [↓reduceIte, binW_k] at hI hr; subst hr
      have hop : exprOp st (.app x.toNat y.toNat) =
          internE (.app (decI (tblW m EID x)) (decI (tblW m EID y))) := by
        simp [exprOp, StateD.expr, hgx, hgy]
      obtain ⟨h1, h2, h3⟩ := mkApp_ok m a hA _ _ _ _ hI
      unfold NodeOK; rw [hop]; exact ⟨h1, h2, h3, hD.above (mkAppW_above hI), mkAppW_mode hI hmode⟩
    · simp only [show (11 : Word) ≠ 10 by decide, ↓reduceIte, binW_k] at hI hr; subst hr
      have hop : exprOp st (.lam nm bi x.toNat y.toNat) =
          internE (.lam (decI (tblW m EID x)) (decI (tblW m EID y))) := by
        simp [exprOp, StateD.expr, hgx, hgy]
      obtain ⟨h1, h2, h3⟩ := mkLam_ok m a hA _ _ _ _ hI
      unfold NodeOK; rw [hop]; exact ⟨h1, h2, h3, hD.above (mkLamW_above hI), mkLamW_mode hI hmode⟩
    · simp only [show (12 : Word) ≠ 10 by decide, show (12 : Word) ≠ 11 by decide,
        ↓reduceIte, binW_k] at hI hr; subst hr
      have hop : exprOp st (.forallE nm bi x.toNat y.toNat) =
          internE (.forallE (decI (tblW m EID x)) (decI (tblW m EID y))) := by
        simp [exprOp, StateD.expr, hgx, hgy]
      obtain ⟨h1, h2, h3⟩ := mkForall_ok m a hA _ _ _ _ hI
      unfold NodeOK; rw [hop]; exact ⟨h1, h2, h3, hD.above (mkForallW_above hI), mkForallW_mode hI hmode⟩
  · by_cases h1 : tblOK m EID x = true <;> by_cases h2 : tblOK m EID y = true <;> simp [h1, h2] at hok hI

theorem node_let (x y z : Word) (nm p q t : Nat) (nd : Bool) (hx : ItemR x p) (hy : ItemR y q)
    (hz : ItemR z t) (hI : nodeW b.data m 13 x y z = some (w, m₁)) :
    NodeOK st (.letE nm p q t nd) a m₁ w := by
  simp only [nodeW, show (13 : Word) ≠ 8 by decide, show (13 : Word) ≠ 9 by decide,
    show (13 : Word) ≠ 10 by decide, show (13 : Word) ≠ 11 by decide,
    show (13 : Word) ≠ 12 by decide, or_false, ↓reduceIte, letW] at hI
  by_cases hok : tblOK m EID x = true ∧ tblOK m EID y = true ∧ tblOK m EID z = true
  · simp only [hok.1, hok.2.1, hok.2.2, not_true_eq_false, ↓reduceIte] at hI
    obtain ⟨hgx, -, hnx⟩ := tbl_read hD.exprs x hok.1
    obtain ⟨hgy, -, hny⟩ := tbl_read hD.exprs y hok.2.1
    obtain ⟨hgz, -, hnz⟩ := tbl_read hD.exprs z hok.2.2
    rw [itemR_eq hx hnx, itemR_eq hy hny, itemR_eq hz hnz]
    have hop : exprOp st (.letE nm x.toNat y.toNat z.toNat nd) =
        internE (.letE (decI (tblW m EID x)) (decI (tblW m EID y)) (decI (tblW m EID z))) := by
      simp [exprOp, StateD.expr, hgx, hgy, hgz]
    obtain ⟨h1, h2, h3⟩ := mkLet_ok m a hA _ _ _ _ _ hI
    unfold NodeOK; rw [hop]; exact ⟨h1, h2, h3, hD.above (mkLetW_above hI), mkLetW_mode hI hmode⟩
  · by_cases h1 : tblOK m EID x = true <;> by_cases h2 : tblOK m EID y = true <;>
      by_cases h3 : tblOK m EID z = true <;> simp [h1, h2, h3] at hok hI

theorem node_proj (x y z : Word) (p q t : Nat) (hx : ItemR x p) (hy : ItemR y q) (hz : ItemR z t)
    (hI : nodeW b.data m 14 x y z = some (w, m₁)) : NodeOK st (.proj p q t) a m₁ w := by
  simp only [nodeW, show (14 : Word) ≠ 8 by decide, show (14 : Word) ≠ 9 by decide,
    show (14 : Word) ≠ 10 by decide, show (14 : Word) ≠ 11 by decide,
    show (14 : Word) ≠ 12 by decide, show (14 : Word) ≠ 13 by decide, or_false,
    ↓reduceIte, projW] at hI
  by_cases hok : y ≠ NONE ∧ tblOK m NID x = true ∧ tblOK m EID z = true
  · have hy0 : y ≠ 18446744073709551615 := hok.1
    simp only [hy0, hok.2.1, hok.2.2, not_true_eq_false, ↓reduceIte] at hI
    obtain ⟨hgx, -, hnx⟩ := tbl_read hD.names x hok.2.1
    obtain ⟨hgz, -, hnz⟩ := tbl_read hD.exprs z hok.2.2
    rw [itemR_eq hx hnx, itemR_eq hy hok.1, itemR_eq hz hnz]
    have hop : exprOp st (.proj x.toNat y.toNat z.toNat) =
        internE (.proj (decI (tblW m NID x)) y.toNat (decI (tblW m EID z))) := by
      simp [exprOp, StateD.expr, StateD.name, hgx, hgz]
    obtain ⟨h1, h2, h3⟩ := mkProj_ok m a hA _ _ _ _ _ hI
    unfold NodeOK; rw [hop]; exact ⟨h1, h2, h3, hD.above (mkProjW_above hI), mkProjW_mode hI hmode⟩
  · by_cases h1 : y = 18446744073709551615 <;> by_cases h2 : tblOK m NID x = true <;>
      by_cases h3 : tblOK m EID z = true <;> simp [h1, h2, h3, NONE] at hok hI

theorem node_lit (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63) (x y z : Word)
    (n : Nat) (hv : NatValR b y z n) (hI : nodeW b.data m 16 x y z = some (w, m₁)) :
    NodeOK st (.natVal n) a m₁ w := by
  simp only [nodeW, show (16 : Word) ≠ 8 by decide, show (16 : Word) ≠ 9 by decide,
    show (16 : Word) ≠ 10 by decide, show (16 : Word) ≠ 11 by decide,
    show (16 : Word) ≠ 12 by decide, show (16 : Word) ≠ 13 by decide,
    show (16 : Word) ≠ 14 by decide, show (16 : Word) ≠ 15 by decide, or_false,
    ↓reduceIte, litW] at hI
  obtain ⟨hcd, -, hdig, hn⟩ := natValR_decN b h64 hsize y z n hv
  cases hN : natDecW b.data m y z with
  | none => rw [hN, litW.k_nat_dec.none] at hI; cases hI
  | some q =>
  obtain ⟨r, m₂⟩ := q
  obtain ⟨l, rfl, hg, hsl, hnm, hpv⟩ :=
    natDecW_val b.data m m₂ y z r hA.1.lit.1 (UInt64.le_of_lt hcd) hdig hN
  rw [hN] at hI
  replace hI := litK_intern hI
  simp only [List.headD_cons, List.tail_cons] at hI
  have hA' := L.Arena.ArenaD.grow m m₂ hg a hA
  have hmo₂ := L.Arena.ModeOK.grows hmode hg
  obtain ⟨h1, h2, h3, hf⟩ := internLit_D m₂ a hA' w m₁ m.top l hsl hnm (ModeOK.slice0 hmo₂ hsl) hI
  rw [hpv, ← hn] at h1 h2 h3
  exact ⟨h1, h2, h3, (hD.frame (grows_frame _ _ hg) (by tapart) (by tapart)).above
    (MemFrame.above hf (by simp [tier1, litSch, REC, SLOT])), MemFrame.modeOK hf (by decide) (by decide) hmo₂⟩

theorem node_lit_str (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63) (x y z : Word)
    (s : String) (hv : StrR b y z s) (hI : nodeW b.data m 17 x y z = some (w, m₁)) :
    NodeOK st (.strVal s) a m₁ w := by
  simp only [nodeW, show (17 : Word) ≠ 8 by decide, show (17 : Word) ≠ 9 by decide,
    show (17 : Word) ≠ 10 by decide, show (17 : Word) ≠ 11 by decide,
    show (17 : Word) ≠ 12 by decide, show (17 : Word) ≠ 13 by decide,
    show (17 : Word) ≠ 14 by decide, show (17 : Word) ≠ 15 by decide,
    show (17 : Word) ≠ 16 by decide, or_false,
    ↓reduceIte, litStrW] at hI
  split at hI
  · cases hI
  rename_i hc0
  cases hP : strPutEscW b.data m y z with
  | none => rw [hP, litStrW.k_str_put_esc.none] at hI; cases hI
  | some q =>
  obtain ⟨l, m₂⟩ := q
  obtain ⟨hg, hsl, hk⟩ :=
    ConAgua.Front.UnescapeLink.strPutEsc_link h64 b hsize m m₂ hA.1.lit.1 y z s hv l hP
  rw [hP] at hI
  simp only [litStrW.k_str_put_esc] at hI
  split at hI
  · cases hI
  split at hI
  · cases hI
  have hA' := L.Arena.ArenaD.grow m m₂ hg a hA
  have hmo₂ := L.Arena.ModeOK.grows hmode hg
  obtain ⟨h1, h2, h3, hf⟩ := internLitStr_D m₂ a hA' w m₁ m.top l hsl s hk (ModeOK.slice0 hmo₂ hsl) hI
  exact ⟨h1, h2, h3, (hD.frame (grows_frame _ _ hg) (by tapart) (by tapart)).above
    (MemFrame.above hf (by simp [tier1, litSch, REC, SLOT])), MemFrame.modeOK hf (by decide) (by decide) hmo₂⟩

theorem node_lit_bytes (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63) (x y z : Word)
    (bs : ByteArray) (hv : HexR b y z bs) (hI : nodeW b.data m 19 x y z = some (w, m₁)) :
    NodeOK st (.byteArrayVal bs) a m₁ w := by
  simp only [nodeW, show (19 : Word) ≠ 8 by decide, show (19 : Word) ≠ 9 by decide,
    show (19 : Word) ≠ 10 by decide, show (19 : Word) ≠ 11 by decide,
    show (19 : Word) ≠ 12 by decide, show (19 : Word) ≠ 13 by decide,
    show (19 : Word) ≠ 14 by decide, show (19 : Word) ≠ 15 by decide,
    show (19 : Word) ≠ 16 by decide, show (19 : Word) ≠ 17 by decide, or_false,
    ↓reduceIte, litBytesW] at hI
  split at hI
  · cases hI
  obtain ⟨v, e, hvy, hez, hq⟩ := hv
  unfold scanQuotedHex at hq
  split at hq
  · cases hq
  rename_i s e' hs
  split at hq
  · rename_i bs' hhex
    obtain ⟨hbb, he⟩ := ScanRes.ok.inj hq
    rw [hbb] at hhex
    rw [← he] at hez
    have hS : StrR b y z s := ⟨v, e', hvy, hez, hs⟩
    cases hP : strPutEscW b.data m y z with
    | none => rw [hP] at hI; simp [litBytesW.k_str_put_esc] at hI
    | some q =>
    obtain ⟨l, m₂⟩ := q
    obtain ⟨hg, hsl, hk⟩ :=
      ConAgua.Front.UnescapeLink.strPutEsc_link h64 b hsize m m₂ hA.1.lit.1 y z s hS l hP
    rw [hP] at hI
    simp only [litBytesW.k_str_put_esc] at hI
    split at hI
    · cases hI
    split at hI
    · cases hI
    obtain ⟨hg₃, hsl₃, hk₃⟩ := hexPack_link m m₂ hA.1.lit.1 hg l hsl s.toUTF8 bs
      (by rw [hk, strWords]) _ (by simp [ByteArray.emptyWithCapacity, ByteArray.size]; rfl) hhex
    have hA' := L.Arena.ArenaD.grow m _ hg₃ a hA
    have hmo₃ := L.Arena.ModeOK.grows hmode hg₃
    obtain ⟨h1, h2, h3, hf⟩ := internLitBytes_D _ a hA' w m₁ m.top _ hsl₃ bs hk₃
      (ModeOK.slice0 hmo₃ hsl₃) hI
    exact ⟨h1, h2, h3, (hD.frame (grows_frame _ _ hg₃) (by tapart) (by tapart)).above
      (MemFrame.above hf (by simp [tier1, litSch, REC, SLOT])), MemFrame.modeOK hf (by decide) (by decide) hmo₃⟩
  · cases hq

omit hA hD hmode in
/-- A universe list whose items are bound level ids: `mapM st.level` is pure. -/
theorem mapM_level (hL : TblR m LID st.levels) :
    ∀ (xs : List Word) (us : List Nat), ItemsR xs us → (∀ x ∈ xs, tblOK m LID x = true) →
      us.mapM st.level = pure (xs.map fun x => decI (tblW m LID x))
  | [], [], _, _ => rfl
  | x :: xs, u :: us, ⟨hx, hxs⟩, hok => by
    obtain ⟨hg, -, hn⟩ := tbl_read hL x (hok x (by simp))
    rw [List.mapM_cons, itemR_eq hx hn,
      mapM_level hL xs us hxs (fun y hy => hok y (by simp [hy]))]
    simp [StateD.level, hg]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

omit hA hD hmode in
theorem lsWords_map (xs : List Word) (hw : ∀ x ∈ xs, (tblW m LID x).toNat < 2 ^ 32) :
    lsWords (xs.map fun x => (decI (tblW m LID x) : LIdx)) = xs.map (tblW m LID) := by
  simp only [lsWords, List.map_map]
  apply List.map_congr_left
  intro x hx
  exact (word_decI (decI (tblW m LID x) : LIdx) _ (hw x hx)).mpr rfl

theorem node_const (x c z : Word) (nm : Nat) (us : List Nat) (hx : ItemR x nm)
    (hus : ItemsR (listN b.data c) us) (hI : nodeW b.data m 15 x c z = some (w, m₁)) :
    NodeOK st (.const nm us) a m₁ w := by
  simp only [nodeW, show (15 : Word) ≠ 8 by decide, show (15 : Word) ≠ 9 by decide,
    show (15 : Word) ≠ 10 by decide, show (15 : Word) ≠ 11 by decide,
    show (15 : Word) ≠ 12 by decide, show (15 : Word) ≠ 13 by decide,
    show (15 : Word) ≠ 14 by decide, or_false, ↓reduceIte, constW] at hI
  have hok : tblOK m NID x = true :=
    Classical.byContradiction fun hok => by simp [hok] at hI
  simp only [hok, not_true_eq_false, ↓reduceIte] at hI
  obtain ⟨hgn, hwn, hn⟩ := tbl_read hD.names x hok
  rw [itemR_eq hx hn]
  cases hP : lsPutW b.data m c with
  | none => simp [hP, constW.k_ls_put] at hI
  | some m₂ =>
  simp only [hP, constW.k_ls_put] at hI
  cases hL : lsinternW m₂ m.top (lsPutL b.data c) with
  | none => simp [hL, constW.k_intern_ls] at hI
  | some p =>
  obtain ⟨g, m₃⟩ := p
  simp only [hL] at hI
  have hg32 : ¬ 4294967296 ≤ g := fun h => by simp [constW.k_intern_ls.abort1 _ _ _ _ h] at hI
  rw [constW.k_intern_ls.arm1 _ _ _ _ hg32] at hI
  have hg32' : g.toNat < 2 ^ 32 := by simp only [UInt64.le_iff_toNat_le] at hg32; simp at hg32; omega
  -- `ls_put`: the pool grew by the items' level handles
  have hpok := hA.1.lit.1
  have hsm := hpok.small
  have h41 := hpok.top41
  have hsz := hsm.tier (m.top >>> 40)
  have hsp := tag_split m.top
  unfold lsPutW at hP
  split at hP
  · cases hP
  rename_i hle
  have hlen : (m.len64 (tierA POOL (m.top >>> 40))).toNat = (m.arr64 (tierA POOL (m.top >>> 40))).size := by
    simp only [Mem.len64]; exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have ht' : (m.top &&& 1099511627775).toNat ≤ (m.arr64 (tierA POOL (m.top >>> 40))).size := by
    have := UInt64.not_lt.mp hle; rw [UInt64.le_iff_toNat_le, hlen] at this; exact this
  obtain ⟨F1, -, F4, F5, F6, F7, F8⟩ := lsLoopM_facts b.data m.top h41 m (c + 1) 0 m₂ hP
    (by simpa using ht') hsz
  obtain ⟨F2, F9⟩ := F8 hpok.ctl
  simp only [UInt64.toNat_zero, Nat.zero_add, Nat.add_zero] at F1 F4 F5 F6
  have htc : (m.top + lsCntN b.data (c + 1) 0).toNat = m.top.toNat + (lsCntN b.data (c + 1) 0).toNat := by
    rw [UInt64.toNat_add]; omega
  have hg : Grows m m₂ := Grows.intro m m₂ hpok F9 (fun j hj => F5 j hj) (by rw [F2, htc]; omega)
    (by rw [F2, htc]; omega)
  have hab : Above64 m m₂ := MemFrame.above (grows_frame _ _ hg) (by simp [POOL, POOL1])
  have hA₂ := L.Arena.ArenaD.grow m m₂ hg a hA
  -- the twin's universe list
  have hxs : itemsN b.data (c + 1) = listN b.data c := rfl
  rw [hxs] at F1 F6 F7
  have hmap := mapM_level m st hD.levels _ us hus F7
  have hwl : ∀ y ∈ listN b.data c, (tblW m LID y).toNat < 2 ^ 32 :=
    fun y hy => (tbl_read hD.levels y (F7 y hy)).2.1
  have hk : sliceL (vpool m₂) m.top.toNat (lsPutL b.data c).toNat =
      lsWords ((listN b.data c).map fun y => (decI (tblW m LID y) : LIdx)) := by
    rw [lsWords_map m _ hwl, sliceL, List.ext_getElem_iff]
    simp only [lsPutL, F1, List.length_ofFn, List.length_map, true_and]
    intro k hk₁ hk₂
    simp only [List.getElem_ofFn, List.getElem_map]
    rw [F6 k (by simpa using hk₂)]; rfl
  have hq : SliceOK m₂ m.top (lsPutL b.data c) := SliceOK.fresh hg F2
  have hmo₂ := L.Arena.ModeOK.grows hmode hg
  obtain ⟨l1, l2, l3, lf⟩ := internLs_D m₂ a hA₂ g m₃ m.top _ hq _ hk (ModeOK.slice0 hmo₂ hq) hL
  obtain ⟨c1, c2, c3, cf⟩ := internConst_D m₃ _ l2 w m₁ (tblW m NID x) g hwn hg32' hI
  have hop : exprOp st (.const x.toNat us) =
      (internLsNode ((listN b.data c).map fun y => (decI (tblW m LID y) : LIdx)) >>= fun lsh =>
        internE (.const (decI (tblW m NID x)) lsh)) := by
    simp [exprOp, StateD.name, hgn, hmap]
  have hok' : AM.ok (exprOp st (.const x.toNat us)) a := by
    rw [hop, AM.ok_bind, l3]; exact ⟨l1, c1⟩
  refine ⟨hok', ?_, ?_, ?_, MemFrame.modeOK cf (by decide) (by decide)
    (MemFrame.modeOK lf (by decide) (by decide) hmo₂)⟩
  · rw [hop] at hok' ⊢; rw [AM.st_bind _ _ _ hok', l3]; exact c2
  · rw [hop, AM.res_bind _ _ _ l1, l3]; exact c3
  · exact ((hD.above hab).above (MemFrame.above lf (by simp [tier1, lsSch, LSREC, LSSLOT, LSHP]))).above
      (MemFrame.above cf (by simp [tier1, constSch, CREC, CSLOT, CLP]))

/-- **Every expression kind**: the node the fields `f` describe is interned. -/
theorem node_ok (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63) (f : Fld)
    (r : ExprRec) (hE : ExprR b r f)
    (hI : nodeW b.data m f.pl f.a f.c f.d = some (w, m₁)) : NodeOK st r a m₁ w := by
  cases r with
  | bvar k => obtain ⟨hp, hx⟩ := hE; rw [hp] at hI; exact node_bvar b m m₁ a st hA hD hmode w k _ _ _ hx hI
  | sort u => obtain ⟨hp, hx⟩ := hE; rw [hp] at hI; exact node_sort b m m₁ a st hA hD hmode w u _ _ _ hx hI
  | app p q =>
    obtain ⟨hp, hx, hy⟩ := hE; rw [hp] at hI
    exact node_bin b m m₁ a st hA hD hmode w 10 (.inl rfl) _ _ _ 0 .default p q hx hy _ rfl hI
  | lam nm bi p q =>
    obtain ⟨hp, hx, hy⟩ := hE; rw [hp] at hI
    exact node_bin b m m₁ a st hA hD hmode w 11 (.inr (.inl rfl)) _ _ _ nm bi p q hx hy _ rfl hI
  | forallE nm bi p q =>
    obtain ⟨hp, hx, hy⟩ := hE; rw [hp] at hI
    exact node_bin b m m₁ a st hA hD hmode w 12 (.inr (.inr rfl)) _ _ _ nm bi p q hx hy _ rfl hI
  | letE nm p q t nd =>
    obtain ⟨hp, hx, hy, hz⟩ := hE; rw [hp] at hI
    exact node_let b m m₁ a st hA hD hmode w _ _ _ nm p q t nd hx hy hz hI
  | proj p q t =>
    obtain ⟨hp, hx, hy, hz⟩ := hE; rw [hp] at hI
    exact node_proj b m m₁ a st hA hD hmode w _ _ _ p q t hx hy hz hI
  | const nm us =>
    obtain ⟨hp, hx, hus⟩ := hE; rw [hp] at hI
    exact node_const b m m₁ a st hA hD hmode w _ _ _ nm us hx hus hI
  | natVal n =>
    rcases hE with ⟨hp, -, hv⟩ | hp
    · rw [hp] at hI
      exact node_lit b m m₁ a st hA hD hmode w h64 hsize _ _ _ n hv hI
    · rw [hp] at hI
      simp [nodeW] at hI
  | strVal s =>
    obtain ⟨hp, hv⟩ := hE; rw [hp] at hI
    exact node_lit_str b m m₁ a st hA hD hmode w h64 hsize _ _ _ s hv hI
  | byteArrayVal bs =>
    obtain ⟨hp, hv⟩ := hE; rw [hp] at hI
    exact node_lit_bytes b m m₁ a st hA hD hmode w h64 hsize _ _ _ bs hv hI

end node

/-- An unbound table entry: the id is not `NONE`. -/
theorem tbl_fresh_ne {m : Mem} {b : ArrId} (i : Word) (hf : tblFresh m b i = true) : i ≠ NONE :=
  tblFresh_ne_tomb i hf

/-- **`apply_expr`'s model refines `parseExprEntryD`**: on fields `f` that con-leche's scanner
relates to the expression record `r` (`ExprR`) and an index word read for `i`, a successful
`apply_expr` is a successful `parseExprEntryD st i r`, with `ArenaD` and `StateDR` after. -/
@[refines ConRon.Arena.Frontend.parseExprEntryD]
theorem applyExprW_refines (b : ByteArray) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (m m' : Mem) (a₀ : AState)
    (st : StateD) (hA : ArenaD m a₀) (hD : StateDR m st) (hmode : ModeOK m) (f : Fld) (i : Nat)
    (r : ExprRec) (hI : ItemR f.idx i) (hE : ExprR b r f)
    (h : applyExprW b.data m f.pl f.idx f.a f.c f.d = some m') :
    AM.ok (parseExprEntryD st i r) a₀ ∧ ArenaD m' (AM.st (parseExprEntryD st i r) a₀) ∧
      StateDR m' (AM.res (parseExprEntryD st i r) a₀) ∧ ModeOK m' := by
  unfold applyExprW at h
  have hfr : tblFresh m EID f.idx = true :=
    Classical.byContradiction fun hf => by simp [hf] at h
  simp only [hfr, ↓reduceIte] at h
  have hnone := hD.exprs.fresh _ _ _ _ hfr
  rw [itemR_eq hI (tbl_fresh_ne _ hfr)]
  obtain ⟨w, m₁, hN, hw, hp⟩ := putK_eq h
  obtain ⟨h1, h2, h3, h4, h5⟩ := node_ok b m m₁ a₀ st hA hD hmode w h64 hsize f r hE hN
  have hfresh : st.freshExpr f.idx.toNat = pure () := by
    simp [StateD.freshExpr, IdTable.bound_eq, hnone]
  rw [parseExprEntryD_eq, hfresh, pure_bind]
  obtain ⟨hok₂, hst₂, hres₂⟩ := AM.bind_pure _
    (fun e => { st with exprs := st.exprs.insert f.idx.toNat e }) a₀ h1
  refine ⟨hok₂, by rw [hst₂]; exact ArenaD.putT _ _ _ h2 EID (.inr (.inr rfl)) _ _ hp, ?_⟩
  rw [hres₂, h3]
  exact ⟨h4.putExpr (MemFrame.refl [] [] m₁) (by simp) (by simp) (by simp) f.idx w hp hw _
    (fun j => IdTable.get?_insert _ _ _ _) rfl rfl,
    MemFrame.modeOK (tblPutW_frame (.inr (.inr rfl)) hp) (h := h5)⟩

end L.Front
