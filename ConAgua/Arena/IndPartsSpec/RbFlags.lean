module

public import ConAgua.Arena.IndPartsSpec.BrsW
public import ConAgua.Arena.IndPartsSpec.BsW
import ConAgua.Arena.RecClassSpec.Classes
import ConAgua.Arena.IndPartsSpec.RulePrefixAt
import ConAgua.Arena.RecLayout.CapsDec
import ConAgua.Arena.IndPartsSpec.FlagsAt
import all ConAgua.Arena.IndParts
import ConAgua.L.WordOff
import ConAgua.Arena.IndPartsSpec.BlockSplitRecs
import ConAgua.Arena.IndInstallSpec.PartsShapeFacts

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

/-- `block_flags_of`'s result `(b, o, n)` against `blockFlagsOf`: `b` the flag, `(o, n)` the slice of
flags words when there are flags. -/
def FlagsOfR (F : Option (List ConLeche.IndFlags)) (r : List Word) (m : Mem) : Prop :=
  (r.headD 0 = 0 ∨ r.headD 0 = 1) ∧ (r.headD 0 != 0) = F.isSome ∧
  ∀ fl, F = some fl → DecB (fun m => decFL m (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat) m fl

/-- **`block_flags_of` is `blockFlagsOf`.** -/
theorem bfoW_ok {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {n : Nat} {m m' : Mem}
    {a : AState} {off l : Word} {blk : List IConstantInfo} {r : List Word}
    (h : bfoW n m off l = some (r, m')) (hS : StageR vis fe m a)
    (hblk : DecB (fun m => decEBlk dn m off.toNat l.toNat) m blk) :
    StageR vis fe m' a ∧ IWGrow m m' ∧ FlagsOfR (ConRon.Arena.blockFlagsOf blk) r m' := by
  rcases n with _ | n
  · simp [bfoW] at h
  rw [show bfoW (n + 1) m off l = bfoW.k_block_flag_recs n (bfrW n m off l) from rfl] at h
  obtain ⟨r1, m1, h1, h⟩ := ipK_inv h (by rfl)
  obtain ⟨hS1, hg1, ns, hd1, hb1, hf1⟩ := bfrW_ok n m m1 a off l blk r1 h1 hS hblk
  simp only [bfoW.k_block_flag_recs] at h
  obtain ⟨b, hb, h⟩ : ∃ b, bfaW n m1 (r1.headD 0) (r1.tail.headD 0) = some b ∧
      bfoW.k_block_flags_all (r1.headD 0) (r1.tail.headD 0) m1 (some b) = some (r, m') := by
    rcases e : bfaW n m1 (r1.headD 0) (r1.tail.headD 0) with _ | b
    · rw [e] at h; cases h
    · rw [e] at h; exact ⟨b, rfl, h⟩
  have hT : iwTop m1 < 2 ^ 64 := (rdW (m1.arr64 CTL) 200).toNat_lt
  have hab := bfaW_ok n m1 _ _ b ns hb hd1 (by omega)
  have hF : ConRon.Arena.blockFlagsOf blk = (flagWs ns).mapM id := by
    rw [ConRon.Arena.blockFlagsOf, hf1]
  simp only [bfoW.k_block_flags_all] at h
  split at h
  · rename_i hb0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst hb0
    refine ⟨hS1, hg1, .inl rfl, ?_, fun fl hfl => ?_⟩
    · rw [hF, ← hab]; rfl
    · rw [hF] at hfl; rw [hfl] at hab; cases hab
  · rename_i hb0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨hS1, hg1, .inr rfl, ?_, fun fl hfl => ?_⟩
    · rw [hF, ← hab]; simp [hb0]
    · show decFL (truncM m1) _ _ = some fl
      simp only [List.headD_cons, List.tail_cons]
      rw [decFL_of_decNL _ _ _ ns (decNL_decB hd1 hb1), ← hF, hfl]

/-! ## `read_block` -/

/-- **A record copied from `q` with the declared flags of words `p + 9`‥`p + 11`** decodes as the
shape `with` those flags. -/
theorem decBS_wf {m : Mem} {q p : Nat} {bs : BlockShape} {F : Option (List ConLeche.IndFlags)}
    (hq : decBS m q = some bs)
    (hc : ∀ j, j < 9 → (m.arr64 IW)[p + j]? = (m.arr64 IW)[q + j]?) (hF : decBF m (p + 9) = some F) :
    decBS m p = some { bs with flags := F } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := decBS_some hq
  have c0 : (m.arr64 IW)[p]? = (m.arr64 IW)[q]? := by simpa using hc 0 (by omega)
  have e1 := decAt_congr (m := m) (decPL m (decMS m)) c0 (hc 1 (by omega))
  have e2 := decAt_congr (m := m) (decPL m (decRS m)) (i := p + 2) (j := q + 2) (hc 2 (by omega))
    (hc 3 (by omega))
  have e4 : iwN m (p + 4) = iwN m (q + 4) := iwN_congr (hc 4 (by omega))
  have e5 : iwH m (p + 5) = (iwH m (q + 5) : Option NIdx) := by
    simp only [iwH, hd?, iwA, aread_apply, hc 5 (by omega)]
  have e6 : iwH m (p + 6) = (iwH m (q + 6) : Option LIdx) := by
    simp only [iwH, hd?, iwA, aread_apply, hc 6 (by omega)]
  have e7 : iwB m (p + 7) = iwB m (q + 7) := by simp only [iwB, bool?, iwA, aread_apply, hc 7 (by omega)]
  have e8 : iwB m (p + 8) = iwB m (q + 8) := by simp only [iwB, bool?, iwA, aread_apply, hc 8 (by omega)]
  rw [decBS]
  simp only [bind, pure]
  rw [e1, h1]; simp only [Option.bind_some]
  rw [e2, h2]; simp only [Option.bind_some]
  rw [e4, h3]; simp only [Option.bind_some]
  rw [e5, h4]; simp only [Option.bind_some]
  rw [e6, h5]; simp only [Option.bind_some]
  rw [e7, h6]; simp only [Option.bind_some]
  rw [e8, h7]; simp only [Option.bind_some]
  rw [hF]; rfl

/-- **`read_block`'s model refines `readBlock`**: the shape (`rbsW_sim`), then its flags
(`bfoW_ok`) in a fresh copy of its record. -/
theorem rbW_sim {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} (c : CallM) (n : Nat) {m : Mem}
    {a : AState} {nPd off l : Word} {blk : List IConstantInfo} (hS : StageR vis fe m a)
    (hblk : DecB (fun m => decEBlk dn m off.toNat l.toNat) m blk)
    (hc : LvlHyp c n dn vis fe m (TshT nPd.toNat blk a)) :
    Sim (readBlockW c n m nPd off l) (ConRon.Arena.readBlock nPd.toNat blk) a
      (fun r x m' a' => RbR x r m' ∧ StageR vis fe m' a' ∧ IWGrow m m') := by
  intro r m' e
  rw [show readBlockW c n m nPd off l = readBlockW.k_read_block_shape c n off l (rbsW c n m nPd off l)
    from rfl] at e
  obtain ⟨r1, m1, h1, e⟩ := ipK_inv e (by rfl)
  obtain ⟨x, a1, hrun1, hR1, hS1, hg1⟩ := rbsW_sim c n hS hblk hc r1 m1 h1
  simp only [readBlockW.k_read_block_shape] at e
  cases x with
  | error ce =>
    obtain ⟨⟨hc0, hc3⟩, s, rfl⟩ := hR1
    split at e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      refine ⟨.error (.invalid s), a1, ?_, rbR_err (s := s) rfl ⟨hc0, hc3⟩, hS1, hg1⟩
      unfold ConRon.Arena.readBlock; simp only [StateT.run_bind, hrun1]; rfl
    · rename_i hn; exact absurd hc0 (by simpa using hn)
  | ok bs =>
    obtain ⟨h0, hd, hsl⟩ := hR1
    split at e
    · rename_i hn; exact absurd h0 (by simpa using hn)
    obtain ⟨q, hq⟩ : ∃ q, r1.tail.headD 0 = q := ⟨_, rfl⟩
    rw [hq] at hd hsl e
    obtain ⟨r2, m2, h2, e⟩ := ipK_inv e (by rfl)
    obtain ⟨hS2, hg2, hF⟩ := bfoW_ok h2 hS1 (hblk.grow (decEBlk_mono _ _ _) hg1)
    simp only [readBlockW.k_block_flags_of] at e
    obtain ⟨p, m3, h3, e⟩ : ∃ p m3, posRecW m2 [rdW (m2.arr64 IW) q, rdW (m2.arr64 IW) (q + 1),
        rdW (m2.arr64 IW) (q + 2), rdW (m2.arr64 IW) (q + 3), rdW (m2.arr64 IW) (q + 4),
        rdW (m2.arr64 IW) (q + 5), rdW (m2.arr64 IW) (q + 6), rdW (m2.arr64 IW) (q + 7),
        rdW (m2.arr64 IW) (q + 8), r2.headD 0, r2.tail.headD 0, r2.tail.tail.headD 0] = some (p, m3) ∧
        readBlockW.k_block_shape_pack c (some (p, m3)) = some (r, m') := by
      rcases e2 : posRecW m2 _ with _ | ⟨p, m3⟩
      · rw [e2] at e; cases e
      · rw [e2] at e; exact ⟨p, m3, rfl, e⟩
    simp only [readBlockW.k_block_shape_pack, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨hS3, hg3, htp, hget⟩ := partsFreshGet h3 hS2 (by simp)
    simp only [List.length_cons, List.length_nil] at htp
    have hg12 := hg1.trans hg2
    have hd2 : DecB (fun m => decBS m q.toNat) m2 bs := hd.grow (decBS_mono _) hg2
    have h12 := partsShapeTop12 hd2
    -- the copied words
    have hqj : ∀ j, j < 12 → (q + UInt64.ofNat j).toNat = q.toNat + j := fun j hj => by
      have : iwTop m2 < 2 ^ 64 := (rdW (m2.arr64 CTL) 200).toNat_lt
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by rw [UInt64_size_eq]; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have hc : ∀ j, j < 9 → iwA (truncM m3) (p.toNat + j) = iwA (truncM m3) (q.toNat + j) := by
      intro j hj
      have hgj := hget j (by simp; omega)
      rw [hgj, truncM_iw_eq (by have := hg3.iw; omega)]
      simp only [iwA, aread_apply]
      rw [hg3.iwGet _ (by omega)]
      have hr : rdW (m2.arr64 IW) (q + UInt64.ofNat j) = (m2.arr64 IW)[q.toNat + j]?.getD 0 := by
        simp only [rdW, hqj j (by omega)]
      have hin : q.toNat + j < (m2.arr64 IW).size := by
        have := hS2.iw.iw; omega
      rw [Array.getElem?_eq_getElem hin] at hr ⊢
      simp only [Option.getD_some] at hr
      rw [← hr]
      match j, hj with
      | 0, _ => simp
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
      | 4, _ => rfl
      | 5, _ => rfl
      | 6, _ => rfl
      | 7, _ => rfl
      | 8, _ => rfl
    have hd3 : decBS (truncM m3) q.toNat = some bs := hd2.grow (decBS_mono _) hg3
    obtain ⟨hF01, hFs, hFd⟩ := hF
    have g9 := hget 9 (by simp); have g10 := hget 10 (by simp); have g11 := hget 11 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at g9 g10 g11
    have hbf : decBF (truncM m3) (p.toNat + 9) = some (ConRon.Arena.blockFlagsOf blk) := by
      simp only [decBF, iwB, iwN, bool?, nat?, g9, Nat.add_assoc, g10, g11, Option.map_some, bind,
        Option.bind_some, hFs]
      cases hB : ConRon.Arena.blockFlagsOf blk with
      | none => rfl
      | some fl =>
        have := (hFd fl hB).grow (decFL_mono _ _) hg3
        simp only [Option.isSome_some, ite_true]
        rw [show decFL (truncM m3) _ _ = some fl from this]; rfl
    have hdp := decBS_wf hd3 (fun j hj => by simpa [iwA, aread_apply] using hc j hj) hbf
    have hT2 : iwTop m2 < 2 ^ 64 := (rdW (m2.arr64 CTL) 200).toNat_lt
    have hcellN : ∀ j, j < 9 → iwN m3 (p.toNat + j) = iwN m2 (q.toNat + j) := fun j hj => by
      have := hc j hj
      rw [truncM_iw_eq (by omega), truncM_iw_eq (by have := hg3.iw; omega)] at this
      simp only [iwN, nat?, this]
      simp only [iwA, aread_apply]; rw [hg3.iwGet _ (by omega)]
    obtain ⟨hsl0, hsl1, hmsb⟩ := hsl
    have h12' := partsShapeTop12 hd
    have hg23 := hg2.trans hg3
    refine ⟨.ok { bs with flags := ConRon.Arena.blockFlagsOf blk }, a1, ?_,
      ⟨rfl, hdp, ?_, ?_, ?_⟩, hS3, (hg12.trans hg3)⟩
    · unfold ConRon.Arena.readBlock; simp only [StateT.run_bind, hrun1]; rfl
    · intro o l' h1 h2
      simp only [List.tail_cons, List.headD_cons] at h1 h2
      rw [show p.toNat = p.toNat + 0 from rfl, hcellN 0 (by omega), Nat.add_zero, iwN_grow hg2 (by omega)] at h1
      rw [hcellN 1 (by omega), iwN_grow hg2 (by omega)] at h2
      exact Nat.le_trans (hsl0 o l' h1 h2) hg23.iw
    · intro o l' h1 h2
      simp only [List.tail_cons, List.headD_cons] at h1 h2
      rw [hcellN 2 (by omega), iwN_grow hg2 (by omega)] at h1
      rw [hcellN 3 (by omega), iwN_grow hg2 (by omega)] at h2
      exact Nat.le_trans (hsl1 o l' h1 h2) hg23.iw
    · simp only [List.tail_cons, List.headD_cons]
      have e0 := hc 0 (by omega); have e1 := hc 1 (by omega)
      rw [truncM_iw_eq (by omega), truncM_iw_eq (by have := hg3.iw; omega)] at e0 e1
      simp only [iwA, aread_apply, Nat.add_zero] at e0 e1
      exact hmsb.copy hg23 (by omega) e0 e1

end L.Ind

end
