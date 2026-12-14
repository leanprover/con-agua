module

public import ConAgua.Front.IndInstallRefine2
import ConAgua.L.WordOff

@[expose] public section

/-!
# `install_ind_d` refines `installIndD`, IV: the three install loops

`inst_types`, `inst_ctors` and `inst_recs` are one loop (`instGo`): for the `j`-th record, its
constant record allocated above `DLP`'s top (`ind_type`/`ind_ctor`/`ind_rec`), its pointer written
at `DLP[bo + j]` (a slot allocated before, below the top). `instGo_twin`: every slot points to a
record that decodes as the twin's constant (`RecAt`), and no other word below the top changed.
-/

open L.Arena
open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec CVRec RuleRec)


namespace L.Front.Ind

/-- The install loops: record `j` by `R` at `ptr m j`, its pointer at `bo + j`. -/
def instGo (R : Nat → Mem → Word → Word → Except Err (Word × Mem)) (ptr : Mem → Word → Word) :
    Nat → Mem → Word → Word → Word → Except Err (Word × Mem)
  | 0, _, _, _, _ => .error .outOfFuel
  | n + 1, m, bo, tn, j =>
    if tn ≤ j then .ok (0, m)
    else match R n m j (ptr m j) with
      | .error e => .error e
      | .ok (q, m₁) => match instGo R ptr n (m₁.set64 DLP (bo + j) q) bo tn (j + 1) with
        | .error e => .error e
        | .ok (_, m') => .ok (0, m')

theorem instTypesE_eq (p : Prog) (to : Word) :
    ∀ n m bo tn j, instTypesE p n m bo to tn j =
      instGo (fun n m _ q => typeE p n m q) (fun _ j => to + 13 * j) n m bo tn j
  | 0, _, _, _, _ => by rw [instTypesE.eq_1]; rfl
  | n + 1, m, bo, tn, j => by
    simp only [instGo]
    by_cases hc : tn ≤ j
    · rw [instTypesE.arm1 (hc1 := hc), ite_eq_left hc]
    · rw [instTypesE.arm2 (hc1 := hc), ite_eq_right hc]
      cases h : typeE p n m (to + 13 * j) with
      | error e => rw [instTypesE.k_ind_type.none]
      | ok x =>
        obtain ⟨q, m₁⟩ := x
        rw [instTypesE.k_ind_type.arm1, instTypesE_eq p to n]
        dsimp only
        cases instGo (fun n m _ q => typeE p n m q) (fun _ j => to + 13 * j) n
          (m₁.set64 DLP (bo + j) q) bo tn (j + 1) with
        | error e => rfl
        | ok y => obtain ⟨u, m'⟩ := y; rfl

theorem instCtorsE_eq (p : Prog) (oo tf : Word) :
    ∀ n m bo on j, instCtorsE p n m bo oo tf on j =
      instGo (fun n m j q => ctorRE p n m q (rdW (m.arr64 IFL) (tf + j))) (fun m j => rdW (m.arr64 IFL) (oo + j))
        n m bo on j
  | 0, _, _, _, _ => by rw [instCtorsE.eq_1]; rfl
  | n + 1, m, bo, on, j => by
    simp only [instGo]
    by_cases hc : on ≤ j
    · rw [instCtorsE.arm1 (hc1 := hc), ite_eq_left hc]
    · rw [instCtorsE.arm2 (hc1 := hc), ite_eq_right hc]
      cases h : ctorRE p n m (rdW (m.arr64 IFL) (oo + j)) (rdW (m.arr64 IFL) (tf + j)) with
      | error e => rw [instCtorsE.k_ind_ctor.none]
      | ok x =>
        obtain ⟨q, m₁⟩ := x
        rw [instCtorsE.k_ind_ctor.arm1, instCtorsE_eq p oo tf n]
        dsimp only
        cases instGo (fun n m j q => ctorRE p n m q (rdW (m.arr64 IFL) (tf + j)))
          (fun m j => rdW (m.arr64 IFL) (oo + j)) n (m₁.set64 DLP (bo + j) q) bo on (j + 1) with
        | error e => rfl
        | ok y => obtain ⟨u, m'⟩ := y; rfl

theorem instRecsE_eq (p : Prog) (ro : Word) :
    ∀ n m bo rn j, instRecsE p n m bo ro rn j =
      instGo (fun n m _ q => recRE p n m q) (fun _ j => ro + 13 * j) n m bo rn j
  | 0, _, _, _, _ => by rw [instRecsE.eq_1]; rfl
  | n + 1, m, bo, rn, j => by
    simp only [instGo]
    by_cases hc : rn ≤ j
    · rw [instRecsE.arm1 (hc1 := hc), ite_eq_left hc]
    · rw [instRecsE.arm2 (hc1 := hc), ite_eq_right hc]
      cases h : recRE p n m (ro + 13 * j) with
      | error e => rw [instRecsE.k_ind_rec.none]
      | ok x =>
        obtain ⟨q, m₁⟩ := x
        rw [instRecsE.k_ind_rec.arm1, instRecsE_eq p ro n]
        dsimp only
        cases instGo (fun n m _ q => recRE p n m q) (fun _ j => ro + 13 * j) n
          (m₁.set64 DLP (bo + j) q) bo rn (j + 1) with
        | error e => rfl
        | ok y => obtain ⟨u, m'⟩ := y; rfl

/-- What an ok install loop from `m` (record `j` on) gives at `m'`. -/
abbrev InstGoPost {α : Type} [Inhabited α] (st : StateD) (a : AState) (xs : List α)
    (f : α → AM IConstantInfo) (bo : Word) (m : Mem) (j : Word) (m' : Mem) : Prop :=
  MemFrame [DLP] [] m m' ∧ topN m DLP ≤ topN m' DLP ∧ LkR m' st ∧ m'.arr8 IN = m.arr8 IN ∧
    (∀ i, 1 ≤ i → i ≤ topN m DLP → (i < bo.toNat + j.toNat ∨ bo.toNat + xs.length ≤ i) →
      wd m' DLP i = wd m DLP i) ∧
    ∀ k, k < xs.length → j.toNat ≤ k →
      (f xs[k]!).run a = .ok (resOf (f xs[k]!) a, a) ∧ topN m DLP < (wd m' DLP (bo.toNat + k)).toNat ∧
      RecAt m' (wd m' DLP (bo.toNat + k)).toNat (resOf (f xs[k]!) a)

/-- **The install loop, both outcomes**, against the twin's `mapM`. `R` at the `k`-th pointer is
the twin's `f` on the `k`-th element (`hR`, for every memory that only differs from `m₀` in `DLP`
and keeps its input bytes). -/
theorem instGo_ref {α : Type} [Inhabited α] {G : Prop} {st : StateD} (a : AState) (xs : List α)
    (f : α → AM IConstantInfo)
    (R : Nat → Mem → Word → Word → Except Err (Word × Mem)) (ptr : Mem → Word → Word) (m₀ : Mem) (bo tn : Word)
    (htn : tn.toNat = xs.length)
    (hR : ∀ n m k, LkR m st → MemFrame [DLP] [] m₀ m → m.arr8 IN = m₀.arr8 IN → k < xs.length →
      RefC G (R n m (UInt64.ofNat k) (ptr m (UInt64.ofNat k)))
        (fun v => InstPost (f xs[k]!) st a m v.1 v.2) (ErrClaim (f xs[k]!) a)) :
    ∀ n (m : Mem) (j : Word), LkR m st → MemFrame [DLP] [] m₀ m → m.arr8 IN = m₀.arr8 IN →
      j.toNat ≤ xs.length → 1 ≤ bo.toNat → bo.toNat + xs.length ≤ topN m DLP + 1 →
      RefC G (instGo R ptr n m bo tn j) (fun v => InstGoPost st a xs f bo m j v.2)
        (ErrClaim ((xs.drop j.toNat).mapM f) a)
  | 0, _, _, _, _, _, _, _, _ => fun _ hk => absurd Err.cls_outOfFuel hk
  | n + 1, m, j, hL, hf, hby, hj, hbo1, hbo => by
    have hps := hL.psize
    have hpt := hL.ptop
    simp only [instGo]
    split
    · rename_i hlj
      have : xs.length ≤ j.toNat := by rw [← htn]; exact UInt64.le_iff_toNat_le.mp hlj
      exact ⟨MemFrame.refl _ _ _, Nat.le_refl _, hL, rfl, fun _ _ _ _ => rfl, fun k hk hk' => by omega⟩
    rename_i hlj
    have hjl : j.toNat < xs.length := by
      rw [← htn]; exact Classical.byContradiction fun h' => hlj (UInt64.le_iff_toNat_le.mpr (by omega))
    have hj' : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    have hdrop : xs.drop j.toNat = xs[j.toNat] :: xs.drop (j.toNat + 1) := List.drop_eq_getElem_cons hjl
    have hxj : xs[j.toNat]! = xs[j.toNat] := getElem!_pos xs _ hjl
    have hR1 := hR n m j.toNat hL hf hby hjl
    rw [hj'] at hR1
    rcases h1 : R n m j (ptr m j) with e | ⟨q, m₁⟩
    · rw [h1] at hR1
      intro hG hk; rw [hdrop, List.mapM_cons, ← hxj]; exact ErrClaim.bind_left (hR1 hG) hk
    rw [h1] at hR1
    obtain ⟨S1, S2, S3, S4, S5⟩ := hR1
    dsimp only at S1 S2 S3 S4 S5 ⊢
    have hbj : (bo + j).toNat = bo.toNat + j.toNat := L.toNat_add_of_lt _ _ (by omega)
    have hj1 : (j + 1).toNat = j.toNat + 1 := L.toNat_add_of_lt _ _ (by simp; omega)
    have hs1 : (m₁.arr64 DLP).size = (m.arr64 DLP).size := S2.size DLP
    have ht1 : topN (m₁.set64 DLP (bo + j) q) DLP = topN m₁ DLP := by
      unfold topN; rw [wd_set_ne _ _ _ _ _ (by omega)]
    have hfr1 : MemFrame [DLP] [] m₁ (m₁.set64 DLP (bo + j) q) := MemFrame.set64 _ DLP (by decide) _ _
    have hL1 : LkR (m₁.set64 DLP (bo + j) q) st := S4.frame hfr1 (by
      rw [ht1, hfr1.size DLP]; exact S4.ptop)
    have htm : topN m DLP ≤ topN m₁ DLP := S2.top
    have hI := instGo_ref a xs f R ptr m₀ bo tn htn hR n _ (j + 1) hL1
      (hf.trans (S2.frame.trans hfr1)) (by rw [Mem.arr8_set64_apply, S2.bytes, hby]) (by omega) hbo1
      (by rw [ht1]; omega)
    rcases h2 : instGo R ptr n (m₁.set64 DLP (bo + j) q) bo tn (j + 1) with e | ⟨u, m'⟩
    · rw [h2] at hI
      intro hG hk; rw [hdrop, List.mapM_cons, ← hxj]
      refine ErrClaim.bind_right S1 (ErrClaim.bind_left ?_) hk
      rw [← hj1]; exact hI hG
    rw [h2] at hI
    obtain ⟨I1, I2, I3, I0, I4, I5⟩ := hI
    dsimp only at I1 I2 I3 I0 I4 I5 ⊢
    rw [RefC_ok]; dsimp only
    rw [hj1] at I4 I5
    rw [ht1] at I2 I4
    have hslot : wd m' DLP (bo.toNat + j.toNat) = q := by
      rw [I4 _ (by omega) (by omega) (.inl (by omega)), ← hbj,
        wd_set_eq _ _ _ _ _ rfl (by rw [hbj, hs1]; omega)]
    refine ⟨S2.frame.trans (hfr1.trans I1), by omega, I3, by rw [I0, Mem.arr8_set64_apply, S2.bytes],
      fun i h1 h2 h3 => ?_, fun k hk hk' => ?_⟩
    · rw [I4 i h1 (by omega) (by omega), wd_set_ne _ _ _ _ _ (by omega), S2.keep i h1 h2]
    · by_cases hkj : k = j.toNat
      · subst hkj
        rw [hslot]
        refine ⟨S1, by omega, ?_⟩
        refine (S5.keep (m' := m₁.set64 DLP (bo + j) q) (by rw [ht1]; exact Nat.le_refl _) (fun i h1 h2 => by
          rw [wd_set_ne _ _ _ _ _ (by omega)])).keep (by rw [ht1]; exact I2) (fun i h1 h2 => ?_)
        rw [ht1] at h2
        exact I4 i (by omega) (by omega) (.inr (by omega))
      · obtain ⟨T1, T2, T3⟩ := I5 k hk (by omega)
        exact ⟨T1, by omega, T3⟩

end L.Front.Ind
