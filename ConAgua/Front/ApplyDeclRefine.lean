module

import ConAgua.Front.ApplyExprRefine
public import Std.Tactic.BVDecide.Normalize.Prop
public import ConAgua.Front.StateDR

@[expose] public section

/-!
# The declaration records' writes: `DLP`, `DECL`

What `lp_put`'s and `decl_push`'s writes do to `DLP` and `DECL` (`lp_fin`, `pushW_facts`), the declarations relation appended to (`DeclsF.push`), the twin's
`mapM st.name` over bound names (`mapM_name`), and `decl_kind`'s ok results (`DeclKindOk`). The
record `apply_decl` pushes refines con-ron's declaration step by `declPush_refines`
(`DeclCvRef.lean`); `apply_decl`'s refinement for both outcomes (`applyDecl_ref`) is in
`ApplyDLineRef.lean`.
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena ConLeche
open ConRon.Arena.Frontend
open ConLeche.Frontend
open L.Front.Fields (rdNatN NONE itemsN listN itemsN_end itemsN_close itemsN_digit
  itemsN_noprog itemsN_other)
open ConAgua.Front.FieldsLink
open L.Scan.Leaves (numEndN)


namespace L.Front

/-! ## Array writes -/

theorem arr_set64 (m : Mem) (a : TieredArray) (i v : Word) (j : Nat) :
    ((m.set64 a i v).arr64 a)[j]? =
      if i.toNat = j ∧ j < (m.arr64 a).size then some v else (m.arr64 a)[j]? := by
  rw [Mem.arr64_set64_same, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : i.toNat = j
  · subst h
    by_cases h2 : i.toNat < (m.arr64 a).size
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem MemFrame.set64' {A : List TieredArray} {C : List Word} {m m₁ : Mem} (h : MemFrame A C m m₁)
    (a : TieredArray) (ha : a ≠ CTL) (hA : a ∈ A) (i v : Word) : MemFrame A C m (m₁.set64 a i v) :=
  h.trans ((MemFrame.set64 m₁ a ha i v).mono (by simpa using hA) (by simp))

/-! ## `lp_put`'s copy loop -/

/-- The end of `lp_put`'s loop: the top word written. -/
theorem lp_fin (m : Mem) (top cnt : Word) (hr : 1 + top.toNat + cnt.toNat ≤ (m.arr64 DLP).size) :
    MemFrame [DLP] [] m (m.set64 DLP 0 (top + cnt)) ∧
    (∀ j, 0 < j → ((m.set64 DLP 0 (top + cnt)).arr64 DLP)[j]? = (m.arr64 DLP)[j]?) ∧
    ((m.set64 DLP 0 (top + cnt)).arr64 DLP)[0]? = some (top + cnt) := by
  refine ⟨MemFrame.set64 _ _ (by decide) _ _, fun j hj => ?_, ?_⟩
  · rw [arr_set64, ite_eq_right (fun h => by simp at h; omega)]
  · rw [arr_set64, ite_eq_left ⟨by simp, by omega⟩]

theorem MemFrame.ofRecM (m : Mem) (x k n o l t v q h : Word) :
    MemFrame [DECL] [] m (L.Front.recM m x k n o l t v q h) := by
  have fr : ∀ m₁ i v, MemFrame [DECL] [] m m₁ → MemFrame [DECL] [] m (m₁.set64 DECL i v) :=
    fun m₁ i v h => MemFrame.set64' h DECL (by decide) (by simp) i v
  unfold L.Front.recM
  exact fr _ _ _ (fr _ _ _ (fr _ _ _ (fr _ _ _ (fr _ _ _ (fr _ _ _ (fr _ _ _
    (MemFrame.set64 m DECL (by decide) _ _)))))))

theorem pushW_facts (m m' : Mem) (k n o l t v q h : Word) (c : Word)
    (hc : rdW (m.arr64 DECL) 0 = c) (hp : pushW m k n o l t v q h = some m')
    (hs : (m.arr64 DECL).size < 2 ^ 63) :
    MemFrame [DECL] [] m m' ∧ c.toNat < 2 ^ 60 ∧ 1 + 8 * c.toNat + 8 ≤ (m.arr64 DECL).size ∧
    (m'.arr64 DECL)[0]? = some (c + 1) ∧
    (∀ j, 0 < j → j < 1 + 8 * c.toNat → (m'.arr64 DECL)[j]? = (m.arr64 DECL)[j]?) ∧
    dw (m'.arr64 DECL) c.toNat 0 = k ∧ dw (m'.arr64 DECL) c.toNat 1 = n ∧
    dw (m'.arr64 DECL) c.toNat 2 = o ∧ dw (m'.arr64 DECL) c.toNat 3 = l ∧
    dw (m'.arr64 DECL) c.toNat 4 = t ∧ dw (m'.arr64 DECL) c.toNat 5 = v ∧
    dw (m'.arr64 DECL) c.toNat 6 = q ∧ dw (m'.arr64 DECL) c.toNat 7 = h := by
  unfold pushW at hp
  rw [hc] at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  rename_i h0 h1
  split at hp
  · cases hp
  rename_i h2
  cases hp
  have hlen : (m.len64 DECL).toNat = (m.arr64 DECL).size := by
    simp only [Mem.len64]; exact toNat_ofNat_size _ hs
  have hc60 : c.toNat < 2 ^ 60 := by
    have := UInt64.not_le.mp h1; rw [UInt64.lt_iff_toNat_lt] at this; simpa using this
  have hx : (1 + c * 8).toNat = 1 + 8 * c.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
  have hroom : 1 + 8 * c.toNat + 8 ≤ (m.arr64 DECL).size := by
    have := UInt64.not_lt.mp h2
    rw [UInt64.le_iff_toNat_le, hlen, UInt64.toNat_add, hx] at this; simp at this; omega
  have e1 : (1 + c * 8 + 1).toNat = 1 + 8 * c.toNat + 1 := by
    rw [UInt64.toNat_add, hx]; simp; omega
  have e2 : (1 + c * 8 + 2).toNat = 1 + 8 * c.toNat + 2 := by
    rw [UInt64.toNat_add, hx]; simp; omega
  have e3 : (1 + c * 8 + 3).toNat = 1 + 8 * c.toNat + 3 := by
    rw [UInt64.toNat_add, hx]; simp; omega
  have e4 : (1 + c * 8 + 4).toNat = 1 + 8 * c.toNat + 4 := by
    rw [UInt64.toNat_add, hx]; simp; omega
  have e5 : (1 + c * 8 + 5).toNat = 1 + 8 * c.toNat + 5 := by
    rw [UInt64.toNat_add, hx]; simp; omega
  have e6 : (1 + c * 8 + 6).toNat = 1 + 8 * c.toNat + 6 := by
    rw [UInt64.toNat_add, hx]; simp; omega
  have e7 : (1 + c * 8 + 7).toNat = 1 + 8 * c.toNat + 7 := by
    rw [UInt64.toNat_add, hx]; simp; omega
  have hsR : ((recM m (1 + c * 8) k n o l t v q h).arr64 DECL).size = (m.arr64 DECL).size :=
    (MemFrame.ofRecM _ _ _ _ _ _ _ _ _ _).size DECL
  refine ⟨?_, hc60, hroom, ?_, fun j hj0 hj => ?_, ?_⟩
  · exact MemFrame.set64' (MemFrame.ofRecM _ _ _ _ _ _ _ _ _ _) DECL (by decide) (by simp) _ _
  · rw [arr_set64, ite_eq_left ⟨by simp, by rw [hsR]; omega⟩]
  · rw [arr_set64]
    simp only [recM, arr_set64, L.Mem.size64_set64, e1, e2, e3, e4, e5, e6, e7, hx]
    simp only [show (0 : Word).toNat = 0 from rfl]
    repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])
  · simp only [dw, arr_set64, recM, L.Mem.size64_set64, e1, e2, e3, e4, e5, e6, e7, hx,
      show (0 : Word).toNat = 0 from rfl, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (repeat (first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])) <;> rfl

/-! ## The declarations relation, appended to -/

theorem sliceL_congr (P P' : Array Word) (o l : Nat) (h : ∀ j, o ≤ j → j < o + l → P'[j]? = P[j]?) :
    sliceL P' o l = sliceL P o l := by
  simp only [sliceL]
  congr 1
  funext k
  rw [h _ (by omega) (by omega)]

theorem DeclAt_mono (D D' P P' : Array Word) (i : Nat) (d : IDeclaration)
    (hD : ∀ j, 0 < j → j < 1 + 8 * i + 8 → D'[j]? = D[j]?)
    (hP : ∀ j, 0 < j → j < 1 + (P[0]?.getD 0).toNat → P'[j]? = P[j]?)
    (htop : (P[0]?.getD 0).toNat ≤ (P'[0]?.getD 0).toNat) (h : DeclAt D P i d) :
    DeclAt D' P' i d := by
  have hw : ∀ k, k < 8 → dw D' i k = dw D i k := fun k hk => by
    simp only [dw]; rw [hD _ (by omega) (by omega)]
  have hcv : ∀ cv, CVAt D P i cv → CVAt D' P' i cv := by
    intro cv ⟨c1, c2, c3, c4⟩
    rw [CVAt, hw 1 (by omega), hw 2 (by omega), hw 3 (by omega), hw 4 (by omega)]
    refine ⟨c1, c2, by omega, ?_⟩
    rw [sliceL_congr P P' _ _ (fun j hj1 hj2 => hP j (by omega) (by omega))]
    exact c4
  cases d with
  | axiomDecl cv => obtain ⟨h0, h1⟩ := h; exact ⟨by rw [hw 0 (by omega)]; exact h0, hcv cv h1⟩
  | defnDecl cv v hh =>
    obtain ⟨h0, h1, h2, h3⟩ := h
    exact ⟨by rw [hw 0 (by omega)]; exact h0, hcv cv h1, by rw [hw 5 (by omega)]; exact h2,
      by rw [hw 6 (by omega), hw 7 (by omega)]; exact h3⟩
  | thmDecl cv v =>
    obtain ⟨h0, h1, h2⟩ := h
    exact ⟨by rw [hw 0 (by omega)]; exact h0, hcv cv h1, by rw [hw 5 (by omega)]; exact h2⟩
  | opaqueDecl cv v =>
    obtain ⟨h0, h1, h2⟩ := h
    exact ⟨by rw [hw 0 (by omega)]; exact h0, hcv cv h1, by rw [hw 5 (by omega)]; exact h2⟩
  | quotDecl kk cv =>
    obtain ⟨h0, h1, h2⟩ := h
    exact ⟨by rw [hw 0 (by omega)]; exact h0, hcv cv h1, by rw [hw 6 (by omega)]; exact h2⟩
  | indDecl _ _ => exact h.elim


theorem DeclAtF_mono (D D' P P' : Array Word) (i : Nat) (d : IDeclaration)
    (hD : ∀ j, 0 < j → j < 1 + 8 * i + 8 → D'[j]? = D[j]?)
    (hP : ∀ j, 0 < j → j < 1 + (P[0]?.getD 0).toNat → P'[j]? = P[j]?)
    (htop : (P[0]?.getD 0).toNat ≤ (P'[0]?.getD 0).toNat) (hPs : P'.size = P.size)
    (h : DeclAtF D P i d) : DeclAtF D' P' i d := by
  cases d with
  | indDecl b nP =>
    have hw : ∀ k, k < 8 → dw D' i k = dw D i k := fun k hk => by
      simp only [dw]; rw [hD _ (by omega) (by omega)]
    obtain ⟨h0, h4, t, ht, hb⟩ := h
    refine ⟨by rw [hw 0 (by omega)]; exact h0, by rw [hw 4 (by omega)]; exact h4, t, by omega, ?_⟩
    rw [hw 2 (by omega), hw 3 (by omega), trunc_congr P P' t hPs (fun j h1 h2 => hP j h1 (by omega))]
    exact hb
  | axiomDecl _ | defnDecl _ _ _ | thmDecl _ _ | opaqueDecl _ _ | quotDecl _ _ =>
    simp only [DeclAtF] at h ⊢
    exact DeclAt_mono D D' P P' i _ hD hP htop h


theorem DeclsF.push (D P D' P' : Array Word) (ds : Array IDeclaration) (x : IDeclaration)
    (h : DeclsF D P ds) (hDs : D'.size = D.size) (hPs : P'.size = P.size)
    (hc : (D'[0]?.getD 0).toNat = ds.size + 1) (hroom : 1 + 8 * (ds.size + 1) ≤ D.size)
    (htop : (P[0]?.getD 0).toNat ≤ (P'[0]?.getD 0).toNat)
    (htop' : (P'[0]?.getD 0).toNat + 1 ≤ P.size)
    (hDo : ∀ j, 0 < j → j < 1 + 8 * ds.size → D'[j]? = D[j]?)
    (hPo : ∀ j, 0 < j → j < 1 + (P[0]?.getD 0).toNat → P'[j]? = P[j]?)
    (hnew : DeclAtF D' P' ds.size x) (hnp : ∀ b nP, x = .indDecl b nP → nP < 2 ^ 63) :
    DeclsF D' P' (ds.push x) := by
  refine ⟨by rw [hDs]; exact h.dsize, by rw [hPs]; exact h.psize, by simpa using hc,
    by rw [hDs]; simpa using hroom, by rw [hPs]; exact htop', fun i hi => ?_, fun i hi b nP e => ?_⟩
  rotate_left
  · simp only [Array.size_push] at hi
    rw [Array.getElem_push] at e
    split at e
    · exact h.npb i _ b nP e
    · exact hnp b nP e
  simp only [Array.size_push] at hi
  rw [Array.getElem_push]
  split
  · rename_i hi'
    exact DeclAtF_mono D D' P P' i _ (fun j hj0 hj => hDo j hj0 (by omega)) hPo htop hPs (h.recs i hi')
  · have : i = ds.size := by omega
    subst this; exact hnew

/-! ## The twin's common data -/

/-- A universe parameter list whose items are bound name ids: `mapM st.name` is pure. -/
theorem mapM_name (m : Mem) (st : StateD) (hN : TblR m NID st.names) :
    ∀ (xs : List Word) (us : List Nat), ItemsR xs us → (∀ x ∈ xs, tblOK m NID x = true) →
      us.mapM st.name = pure (xs.map fun x => decI (tblW m NID x))
  | [], [], _, _ => rfl
  | x :: xs, u :: us, ⟨hx, hxs⟩, hok => by
    obtain ⟨hg, -, hn⟩ := tbl_read hN x (hok x (by simp))
    rw [List.mapM_cons, itemR_eq hx hn,
      mapM_name m st hN xs us hxs (fun y hy => hok y (by simp [hy]))]
    simp [StateD.name, hg]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- The record a kind word `k` stands for (`decl_kind`'s result). -/
def declOf (k q hn : Word) (cvp : IConstantVal) (e : EIdx) : IDeclaration :=
  if k = 1 then .axiomDecl cvp
  else if k = 2 then .defnDecl cvp e (hintW q hn)
  else if k = 3 then .thmDecl cvp e
  else if k = 4 then .opaqueDecl cvp e
  else .quotDecl (quotW q) cvp

/-- What `decl_kind` returns, `(k, q)`, on a successful run: the kind of the record and its hint
word, by the line's kind `pl` (`declKind_ref`'s ok half). -/
def DeclKindOk (pl hk hn flag k q : Word) : Prop :=
  (pl = 20 ∧ flag = 0 ∧ k = 1) ∨
    (pl = 21 ∧ flag = 1 ∧ k = 2 ∧ q = hk ∧ hk ≠ 0 ∧ hk ≤ 3 ∧ ¬ (hk = 3 ∧ hn = NONE)) ∨
    (pl = 22 ∧ k = 3) ∨ (pl = 23 ∧ flag = 0 ∧ k = 4) ∨
    (pl = 24 ∧ k = 5 ∧ q = flag ∧ flag ≠ 0 ∧ flag ≤ 4)

theorem DeclKindOk.k5 {pl hk hn flag k q : Word} (h : DeclKindOk pl hk hn flag k q) :
    k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  rcases h with ⟨-, -, h⟩ | ⟨-, -, h, -⟩ | ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ <;> simp [h]

end L.Front
