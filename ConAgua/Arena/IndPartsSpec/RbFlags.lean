module

public import ConAgua.Arena.IndPartsSpec.Bf
public import ConAgua.Arena.IndPartsSpec.BsW
import ConAgua.Arena.RecClassSpec.Classes
import ConAgua.Arena.IndPartsSpec.RulePrefixAt
import ConAgua.Arena.RecLayout.CapsDec
import ConAgua.Arena.IndPartsSpec.FlagsAt
import all ConAgua.Arena.IndParts
import ConAgua.L.WordOff

@[expose] public section

/-!
# RbFlags: `ConRon.Arena.blockFlagRecs`, `ConRon.Arena.blockFlagsOf`

What `block_flag_recs`, `block_flags_all` and `block_flags_of` compute (`bfrW_ok`, `bfaW_ok`,
`bfoW_ok`): the declared flags of a block's leading type records, as an `IW` slice of flags words.
-/

noncomputable section

open ConRon.Arena

namespace L.Ind

open L.Arena

/-- The flags a slice of flags words (as numbers) stands for. -/
def flagWs (ns : List Nat) : List (Option ConLeche.IndFlags) :=
  ns.map fun k => flagsOfWord (UInt64.ofNat k)

/-- **An `indInfo` record's flags word**, read in any memory the pools grew into. -/
theorem partsErFlags {m m1 : Mem} (hg : IWGrow m m1) {q : Nat} {cv : IConstantVal} {c : IIndCaps}
    (h : decCI (erA (truncM m)) q = some (.indInfo cv c)) (hq : q < 2 ^ 64) :
    flagsOfWord (erRd m1 (UInt64.ofNat q + (CI.indCaps + Caps.flags))) = c.flags ∧
      (erRd m1 (UInt64.ofNat q + (CI.indCaps + Caps.flags))).toNat < 2 ^ 64 := by
  obtain ⟨-, -, hc⟩ := decCI_indInfo h
  obtain ⟨-, -, -, -, -, -, hfl⟩ := decCaps_eq_some.mp hc
  simp only [flg?, Option.map_eq_some_iff] at hfl
  obtain ⟨x, hx, hxf⟩ := hfl
  have hx' := truncM_er_get hx
  have hlt := erecP_lt64 hx'
  have hw : (UInt64.ofNat q + (CI.indCaps + Caps.flags)).toNat = q + CI.indCaps.toNat + Caps.flags.toNat := by
    have := Caps.flags_lt
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' hq]
    have h1 : CI.indCaps.toNat + Caps.flags.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (a := CI.indCaps.toNat + Caps.flags.toNat) (by simpa using h1)]
    simp; omega
  rw [L.Arena.erRd_of _ _ (by rw [hw]; exact hg.ext _ _ hx')]
  exact ⟨hxf, x.toNat_lt⟩

/-- **`block_flag_recs` is `blockFlagRecs`**: the block an `EREC` slice of constant records decoded
below the tops; the result a fresh `IW` slice of flags words (as numbers) below the top. -/
theorem bfrW_ok {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} (n : Nat) :
    ∀ (m m' : Mem) (a : AState) (off l : Word) (blk : List IConstantInfo) (r : List Word),
    bfrW n m off l = some (r, m') → StageR vis fe m a →
    DecB (fun m => decEBlk dn m off.toNat l.toNat) m blk →
    StageR vis fe m' a ∧ IWGrow m m' ∧ ∃ ns, decNL m' (r.headD 0).toNat (r.tail.headD 0).toNat = some ns ∧
      (r.headD 0).toNat + (r.tail.headD 0).toNat ≤ iwTop m' ∧ flagWs ns = ConRon.Arena.blockFlagRecs blk := by
  induction n with
  | zero => intro m m' a off l blk r h; simp [bfrW] at h
  | succ n ih =>
    intro m m' a off l blk r h hS hblk
    have hnil : ∀ (b : List IConstantInfo), ConRon.Arena.blockFlagRecs b = [] →
        r = [0, 0] → m' = m → StageR vis fe m' a ∧ IWGrow m m' ∧ ∃ ns,
          decNL m' (r.headD 0).toNat (r.tail.headD 0).toNat = some ns ∧
          (r.headD 0).toNat + (r.tail.headD 0).toNat ≤ iwTop m' ∧ flagWs ns = ConRon.Arena.blockFlagRecs b := by
      intro b hb hr hm; subst hr hm
      exact ⟨hS, IWGrow.refl _, [], by simp [decNL], by simp, by rw [hb]; rfl⟩
    by_cases hl : l = 0
    · rw [bfrW.arm1 n m off l hl] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have : blk = [] := by subst hl; exact partsBlk_nil hblk
      subst this
      exact hnil [] rfl rfl rfl
    obtain ⟨q, x, rest, rfl, hoff, hqb, hkw, hx, hrest⟩ := ipBlkHead hl hblk
    by_cases h3 : ciKind x = 3
    · rw [bfrW.arm3 n m off l hl (by rw [hoff, hkw, (ciKind_w x 3 (by omega)).mpr h3]; rfl)] at h
      obtain ⟨r1, m1, h1, h⟩ := ipK_inv h (by rfl)
      obtain ⟨hS1, hg1, ns, hd1, hb1, hf1⟩ := ih m m1 a (off + 1) (l - 1) rest r1 h1 hS hrest
      rw [bfrW.k_block_flag_recs] at h
      obtain ⟨r2, m2, h2, h⟩ := ipK_inv h (by rfl)
      simp only [bfrW.k_sl_cons, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hoff] at h2
      obtain ⟨hS2, hg2, hd2, ht2⟩ := consW_stageN h2 hS1 hb1 hd1
      obtain ⟨cv, c, rfl⟩ : ∃ cv c, x = .indInfo cv c := by
        cases x <;> simp [ciKind] at h3; exact ⟨_, _, rfl⟩
      obtain ⟨hfw, -⟩ := partsErFlags hg1 hx hqb
      refine ⟨hS2, hg1.trans hg2, _, hd2, by simp only [List.headD_cons, List.tail_cons]; omega, ?_⟩
      simp only [flagWs, List.map_cons, ConRon.Arena.blockFlagRecs, UInt64.ofNat_toNat, hfw]
      exact congrArg _ hf1
    · rw [bfrW.arm2 n m off l hl (by rw [hoff, hkw]; exact fun e => h3 ((ciKind_w x 3 (by omega)).1 e))] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine hnil _ ?_ rfl rfl
      cases x <;> simp [ciKind] at h3 ⊢ <;> rfl

theorem decFL_succ (m : Mem) (off n : Nat) :
    decFL m off (n + 1) = (do
      let x ← (iwA m off).bind flagsOfWord
      let xs ← decFL m (off + 1) n
      pure (x :: xs)) := by
  have e1 : decFL m off (n + 1) = (List.range (n + 1)).mapM (fun j => (iwA m (off + j)).bind flagsOfWord) :=
    rfl
  have e2 : decFL m (off + 1) n = (List.range n).mapM (fun j => (iwA m (off + 1 + j)).bind flagsOfWord) := rfl
  rw [e1, e2, mapM_shift_succ (fun i => (iwA m i).bind flagsOfWord) off n]

/-- **The flags of a slice of flags words**: decoded word by word, they are the slice's flags, all
present. -/
theorem decFL_of_decNL (m : Mem) : ∀ (l o : Nat) (ns : List Nat), decNL m o l = some ns →
    decFL m o l = (flagWs ns).mapM id
  | 0, o, ns, h => by
    simp only [decNL, List.range_zero, List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | l + 1, o, ns, h => by
    rw [decNL_succ] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨x, hx, xs, hxs, rfl⟩ := h
    rw [decFL_succ, decFL_of_decNL m l (o + 1) xs hxs]
    simp only [iwN, nat?, Option.map_eq_some_iff] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    simp only [hw, flagWs, List.map_cons, List.mapM_cons, UInt64.ofNat_toNat, Option.bind_some, id]

/-- **`block_flags_all` is the `mapM id` of `blockFlagsOf`**: `0` exactly when some word of the
slice is `0` (no flags). -/
theorem bfaW_ok (n : Nat) : ∀ (m : Mem) (o k b : Word) (ns : List Nat), bfaW n m o k = some b →
    decNL m o.toNat k.toNat = some ns → o.toNat + k.toNat < 2 ^ 64 →
    (b != 0) = ((flagWs ns).mapM id).isSome := by
  induction n with
  | zero => intro m o k b ns h; simp [bfaW] at h
  | succ n ih =>
    intro m o k b ns h hd hb
    by_cases hk : k = 0
    · rw [bfaW.arm1 n m o k hk] at h
      cases h
      subst hk
      simp only [UInt64.toNat_zero, decNL, List.range_zero, List.mapM_nil, pure, Option.some.injEq] at hd
      subst hd; rfl
    obtain ⟨K, hK⟩ : ∃ K, k.toNat = K + 1 :=
      ⟨k.toNat - 1, by have : k.toNat ≠ 0 := fun e => hk (UInt64.toNat_inj.mp (by simpa using e)); omega⟩
    rw [hK, decNL_succ] at hd
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hd
    obtain ⟨x, hx, xs, hxs, rfl⟩ := hd
    simp only [iwN, nat?, Option.map_eq_some_iff] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    simp only [iwA, aread_apply] at hw
    have hr : rdW (m.arr64 IW) o = w := rdW_of_get? rfl hw
    by_cases h0 : w = 0
    · rw [bfaW.arm2 n m o k hk (by rw [hr, h0])] at h
      cases h
      subst h0
      simp [flagWs, flagsOfWord]
    · rw [bfaW.arm3 n m o k hk (by rw [hr]; exact h0)] at h
      have h1 : (o + 1).toNat = o.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have h2 : (k - 1).toNat = K := partsPred_of hK
      have := ih m (o + 1) (k - 1) b xs h (by rw [h1, h2]; exact hxs) (by rw [h1, h2]; omega)
      rw [this]
      have hfw : flagsOfWord w = some ⟨w &&& 1 != 0, w &&& 2 != 0, w &&& 4 != 0, w &&& 8 != 0,
          w &&& 16 != 0⟩ := by simp [flagsOfWord, h0]
      simp only [flagWs, List.map_cons, List.mapM_cons, UInt64.ofNat_toNat, hfw, id, bind,
        Option.bind_some]
      cases (List.map (fun k => flagsOfWord (UInt64.ofNat k)) xs).mapM id <;> rfl

end L.Ind

end
