module

import ConAgua.Front.NatDecBigVal
import ConAgua.Front.UnescapeLink
public import ConAgua.Scan.EscLink
import ConAgua.Scan.Utf8Link
public import ConAgua.Front.StateDR
public import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# The pieces of `apply_expr`'s refinement

The arena side of an expression line, for its refinement (`applyExpr_ref`, `ApplyExprRef.lean`):
the leaf interns under `ArenaD`, the memory frames of the derived-range constructors, the twin's
node of a record (`exprOp`, `parseExprEntryD_eq`) and `hex_pack`'s packing.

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

theorem internSort_D (u : Word) (hu : HW u) (hI : sointernW m u = some (r, m')) :
    AM.ok (internE (.sort (decI u))) a ∧ ArenaD m' (AM.st (internE (.sort (decI u))) a) ∧
    AM.res (internE (.sort (decI u))) a = decI r ∧
    MemFrame [sortSch.ra, tier1 sortSch.ra, sortSch.sa, tier1 sortSch.sa, SOLP, tier1 SOLP] [sortSch.ca, sortSch.ca + 1] m m' := by
  obtain ⟨hok, hD', hres⟩ := L.Arena.internSort_D m a hA u r hu m' hI
  exact ⟨hok, hD', hres, sointernW_frame (hI := hI)⟩

theorem internConst_D (f x : Word) (hf : HW f) (hx : HW x)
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

/-- A bound table entry: the table's value, a 32-bit handle, and the id is not `NONE`. -/
theorem tbl_read {k : IdxKind} {m : Mem} {b : ArrId} {t : IdTable (Idx k)} (h : TblR m b t)
    (i : Word) (hok : tblOK m b i = true) :
    t.get? i.toNat = some (decI (tblW m b i)) ∧ HW (tblW m b i) ∧ i ≠ NONE := by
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
  simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat, UInt8.toNat_toUInt64]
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
        rw [ite_eq_left trivial, ite_eq_left (by omega)]; rfl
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


end L.Front
