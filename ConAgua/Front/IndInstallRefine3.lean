module

public import ConAgua.Front.IndInstallRefine2
import ConAgua.L.WordOff
import ConAgua.Front.IndApplyRefine
public import ConAgua.Arena.RecLayout.RuleDec
import ConAgua.Arena.DeclRec

@[expose] public section

/-!
# `install_ind_d` refines `installIndD`, III: the recursor records

`ruleW_twin` (`parse_rule_d` against `parseRuleD`), `rulesW_twin` (`ind_rules`: the rules as a
fresh slice of 11-word records, `decRules`), `recRW_twin` (`ind_rec` against the twin's `recInfo`
constant).
-/

open L.Arena
open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec CVRec RuleRec)
open ConAgua.Front.FieldsLink
open L.Front.Fields (listN itemsN)


namespace L.Front.Ind

/-! ## A rule's words -/

theorem ruleM_frame (m : Mem) (q n nf e : Word) : MemFrame [DLP] [] m (ruleM m q n nf e) := by
  unfold ruleM
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  exact MemFrame.set64 _ DLP (by decide) _ _

/-- `parse_rule_d`'s stores hold the rule's fields (`RuleRecW`). -/
theorem ruleM_recW (m : Mem) (q n nf e : Word) (hs : q.toNat + Rule.size.toNat ≤ (m.arr64 DLP).size)
    (hq : q.toNat + Rule.size.toNat < 2 ^ 64) :
    RuleRecW (aread ((ruleM m q n nf e).arr64 DLP)) q.toNat n nf 0 0 0 0 0 e := by
  have h := ruleRecW_set64 (m := m) (A := DLP) (w0 := n) (w1 := nf) (w2 := 0) (w3 := 0) (w4 := 0)
    (w5 := 0) (w6 := 0) (w7 := e) hs hq
  have e0 : q + Rule.ctor = q :=
    UInt64.toNat_inj.mp (by rw [fld_toNat Rule.ctor_lt hq, ctor_add])
  rwa [e0] at h

/-- `parse_rule_d`'s words decode as the rule. -/
theorem ruleM_dec (m : Mem) (q n nf e : Word) (hs : q.toNat + Rule.size.toNat ≤ (m.arr64 DLP).size)
    (hq : q.toNat + Rule.size.toNat < 2 ^ 64) (hn : HW n) (he : HW e)
    (P : Array Word)
    (h : ∀ k, k < Rule.size.toNat → P[q.toNat + k]? = some (wd (ruleM m q n nf e) DLP (q.toNat + k))) :
    decRule (aread P) q.toNat = some ⟨decI n, nf.toNat, .plain, decI e⟩ := by
  have hW := (ruleM_recW m q n nf e hs hq).shift (b := aread P) (e := q.toNat) (fun j hj => by
    rw [aread_apply, aread_apply, h j hj,
      wd_some _ _ _ (by rw [(ruleM_frame m q n nf e).size DLP]; omega)])
  exact decRule_of_words hW hn he (hW.plain rfl)

/-- `parse_rule_d` writes only its record's words. -/
theorem ruleM_out (m : Mem) (q n nf e : Word) (hq : q.toNat + Rule.size.toNat < 2 ^ 64) (j : Nat)
    (hj : j < q.toNat ∨ q.toNat + Rule.size.toNat ≤ j) : wd (ruleM m q n nf e) DLP j = wd m DLP j := by
  have e : ∀ f : Word, f.toNat < Rule.size.toNat → (q + f).toNat ≠ j := fun f hf => by
    rw [fld_toNat hf hq]; omega
  have := Rule.size_pos
  unfold ruleM
  rw [wd_set_ne _ _ _ _ _ (e _ Rule.rhs_lt), wd_set_ne _ _ _ _ _ (e _ Rule.pinsLen_lt),
    wd_set_ne _ _ _ _ _ (e _ Rule.pinsOff_lt), wd_set_ne _ _ _ _ _ (e _ Rule.lvlsLen_lt),
    wd_set_ne _ _ _ _ _ (e _ Rule.lvlsOff_lt), wd_set_ne _ _ _ _ _ (e _ Rule.fire_lt),
    wd_set_ne _ _ _ _ _ (e _ Rule.nfields_lt), wd_set_ne _ _ _ _ _ (by omega)]


/-! ## `parse_rule_d`, `ind_rules` -/

theorem RuleF.congr {m m' : Mem} {q : Nat} {ru : RuleRec} (h : m'.arr64 IFL = m.arr64 IFL)
    (hR : RuleF m q ru) : RuleF m' q ru := by
  unfold RuleF wd at *; rw [h]; exact hR

theorem w_addmul (lo j : Word) (c : Nat) (hc : c < 2 ^ 32) (h : lo.toNat + c * j.toNat < 2 ^ 64) :
    (lo + (UInt64.ofNat c) * j).toNat = lo.toNat + c * j.toNat := by
  have hc' : (UInt64.ofNat c).toNat = c := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  rw [UInt64.toNat_add, UInt64.toNat_mul, hc', Nat.mod_eq_of_lt (a := c * j.toNat) (by omega)]
  omega

/-- A slice's `j`-th record `lo + c * j` (records of `c` words), as a number. -/
theorem w_addmulW (lo c j : Word) (h : lo.toNat + c.toNat * j.toNat < 2 ^ 64) :
    (lo + c * j).toNat = lo.toNat + c.toNat * j.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (a := c.toNat * j.toNat) (by omega)]
  omega

/-- What an ok `parse_rule_d` from `m` gives at `m'`: the twin's `parseRuleD` runs, the rule's
words at `q`, the rest of the pool kept. -/
abbrev RulePost (st : StateD) (a : AState) (ru : RuleRec) (m : Mem) (q : Word) (m' : Mem) : Prop :=
  (ConRon.Arena.Frontend.parseRuleD st ru).run a = .ok (resOf (ConRon.Arena.Frontend.parseRuleD st ru) a, a) ∧ MemFrame [DLP] [] m m' ∧
    (∀ j, (j < q.toNat ∨ q.toNat + Rule.size.toNat ≤ j) → wd m' DLP j = wd m DLP j) ∧
    (∀ P : Array Word, (∀ k, k < Rule.size.toNat → P[q.toNat + k]? = some (wd m' DLP (q.toNat + k))) →
      decRule (aread P) q.toNat = some (resOf (ConRon.Arena.Frontend.parseRuleD st ru) a)) ∧
    m'.arr8 IN = m.arr8 IN

/-- **`parse_rule_d`, both outcomes**: against `parseRuleD` (its constructor name read, then its
right-hand side's). -/
@[refines ConRon.Arena.Frontend.parseRuleD]
theorem rule_ref (p : Prog) {G : Prop} {m : Mem} {st : StateD} (a : AState) (hD : LkR m st) {q rp : Word} {ru : RuleRec}
    (hR : RuleF m rp.toNat ru) (hrp : rp.toNat + 3 < 2 ^ 63)
    (hs : q.toNat + Rule.size.toNat ≤ (m.arr64 DLP).size) (hq : q.toNat + Rule.size.toNat < 2 ^ 64) :
    RefC G (ruleE p m q rp) (fun v => RulePost st a ru m q v.2)
      (ErrClaim (ConRon.Arena.Frontend.parseRuleD st ru) a) := by
  obtain ⟨n0, f0, e0⟩ := hR
  have r0 : rdW (m.arr64 IFL) rp = wd m IFL rp.toNat := rfl
  have r1 : rdW (m.arr64 IFL) (rp + 1) = wd m IFL (rp.toNat + 1) := by
    rw [rdW_wdI _ _ _ _ (by simp; omega)]; rfl
  have r2 : rdW (m.arr64 IFL) (rp + 2) = wd m IFL (rp.toNat + 2) := by
    rw [rdW_wdI _ _ _ _ (by simp; omega)]; rfl
  have hpr : ConRon.Arena.Frontend.parseRuleD st ru = (st.name ru.ctor >>= fun c =>
      getDeclD st ru.rhs >>= fun e => pure (IRecRule.mk c ru.nfields .plain e)) := rfl
  simp only [ruleE]
  rw [r0]
  rcases h1 : tblGetE m NID R_UNDEFINED_NAME_INDEX (wd m IFL rp.toNat) with e | nh
  · rw [ruleE.k_name_get.none]
    intro _ hk
    obtain ⟨rfl, hg, -⟩ := hD.names.getE_rej m NID st.names h1 hk
    rw [n0.1] at hg
    rw [hpr]
    exact ErrClaim.bind_left (fun _ => ⟨_, by simp [StateD.name, hg]; rfl, rfl⟩) hk
  obtain ⟨hokN, rfl⟩ := tblGetE_ok h1
  rw [ruleE.k_name_get.arm1]
  obtain ⟨n1, n2⟩ := lkR_name hD a (show lkW m NID (wd m IFL rp.toNat) = some (tblW m NID (wd m IFL rp.toNat)) by simp [lkW, hokN])
  rw [n0.1] at n1
  rw [r2]
  rcases h2 : tblGetE m EID R_UNDEFINED_EXPR_INDEX (wd m IFL (rp.toNat + 2)) with e | eh
  · rw [ruleE.k_expr_get.none]
    intro _ hk
    obtain ⟨rfl, hg, -⟩ := hD.exprs.getE_rej m EID st.exprs h2 hk
    rw [e0.1] at hg
    rw [hpr]
    exact ErrClaim.bind_right n1 (ErrClaim.bind_left
      (fun _ => ⟨_, by simp [getDeclD, StateD.expr, hg]; rfl, rfl⟩)) hk
  obtain ⟨hokE, rfl⟩ := tblGetE_ok h2
  rw [ruleE.k_expr_get.arm1, RefC_ok]
  obtain ⟨y1, y2⟩ := lkR_expr hD a (show lkW m EID (wd m IFL (rp.toNat + 2)) = some (tblW m EID (wd m IFL (rp.toNat + 2))) by simp [lkW, hokE])
  rw [e0.1] at y1
  simp only [Mem.arr64_set64_ne _ _ _ _ _ (show (IFL : TieredArray) ≠ DIND by decide), r1]
  clear h1 h2
  generalize tblW m NID (wd m IFL rp.toNat) = nh at *
  generalize tblW m EID (wd m IFL (rp.toNat + 2)) = eh at *
  show RulePost st a ru m q (ruleM m q nh (wd m IFL (rp.toNat + 1)) eh)
  have hrun : (ConRon.Arena.Frontend.parseRuleD st ru).run a =
      .ok (⟨decI nh, ru.nfields, .plain, decE eh⟩, a) := by
    unfold ConRon.Arena.Frontend.parseRuleD; rw [run_bind _ _ a _ n1, run_bind _ _ a _ y1]; rfl
  unfold RulePost
  rw [resOf_eq hrun]
  refine ⟨hrun, ruleM_frame _ _ _ _ _, fun j hj => ruleM_out _ _ _ _ _ hq j hj, fun P hP => ?_, rfl⟩
  rw [ruleM_dec m q _ _ _ hs hq n2 y2 P hP, f0.1, decE_eq]

/-- What an ok `ind_rules_go` from `m` gives at `m'`: the pool written only in the rules' slice from
the `j`-th on, each of those rules the twin's. -/
abbrev RulesGoPost (st : StateD) (a : AState) (lo o : Word) (rules : List RuleRec) (m : Mem)
    (j : Word) (m' : Mem) : Prop :=
  MemFrame [DLP] [] m m' ∧
    (∀ i, (i < lo.toNat + Rule.size.toNat * j.toNat ∨ lo.toNat + Rule.size.toNat * rules.length ≤ i) →
      wd m' DLP i = wd m DLP i) ∧
    (∀ k (hk : k < rules.length), j.toNat ≤ k →
      (ConRon.Arena.Frontend.parseRuleD st rules[k]).run a = .ok (resOf (ConRon.Arena.Frontend.parseRuleD st rules[k]) a, a) ∧
      ∀ P : Array Word, (∀ i, i < Rule.size.toNat →
          P[lo.toNat + Rule.size.toNat * k + i]? = some (wd m' DLP (lo.toNat + Rule.size.toNat * k + i))) →
        decRule (aread P) (lo.toNat + Rule.size.toNat * k) = some (resOf (ConRon.Arena.Frontend.parseRuleD st rules[k]) a)) ∧
    m'.arr8 IN = m.arr8 IN

/-- **`ind_rules_go`, both outcomes**: the rules from the `j`-th on; a reject is the twin's `mapM`
of `parseRuleD` failing on them. -/
theorem rulesGo_ref (p : Prog) {G : Prop} {st : StateD} (a : AState) {lo o l : Word} {rules : List RuleRec}
    (hl : l.toNat = rules.length) (ho : o.toNat + 3 * rules.length < 2 ^ 63) :
    ∀ n (m : Mem) (j : Word), LkR m st →
      (∀ k (hk : k < rules.length), RuleF m (o.toNat + 3 * k) rules[k]) →
      lo.toNat + Rule.size.toNat * rules.length ≤ (m.arr64 DLP).size → 1 ≤ lo.toNat →
      j.toNat ≤ rules.length →
      RefC G (rulesGoE p n m lo o l j) (fun v => RulesGoPost st a lo o rules m j v.2)
        (ErrClaim ((rules.drop j.toNat).mapM (ConRon.Arena.Frontend.parseRuleD st)) a)
  | 0, _, _, _, _, _, _, _ => by
    simp only [rulesGoE.eq_def]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | n + 1, m, j, hL, hRF, hlo, hlo1, hj => by
    have hps := hL.psize
    by_cases hlj : l ≤ j
    · rw [rulesGoE.arm1 (hc1 := hlj)]
      have : rules.length ≤ j.toNat := by rw [← hl]; exact UInt64.le_iff_toNat_le.mp hlj
      exact ⟨MemFrame.refl _ _ _, fun _ _ => rfl, fun k hk hk' => by omega, rfl⟩
    rw [rulesGoE.arm2 (hc1 := hlj)]
    have hjl : j.toNat < rules.length := by
      rw [← hl]; exact Classical.byContradiction fun h' => hlj (UInt64.le_iff_toNat_le.mpr (by omega))
    have hS : Rule.size.toNat * j.toNat + Rule.size.toNat ≤ Rule.size.toNat * rules.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjl
    have hw1 : (lo + Rule.size * j).toNat = lo.toNat + Rule.size.toNat * j.toNat :=
      w_addmulW lo Rule.size j (by omega)
    have hw3 : (o + 3 * j).toNat = o.toNat + 3 * j.toNat := w_addmul o j 3 (by decide) (by omega)
    have hR1 := rule_ref p (G := G) a hL (by rw [hw3]; exact hRF _ hjl) (by omega)
      (by rw [hw1]; omega) (by rw [hw1]; omega) (q := lo + Rule.size * j) (rp := o + 3 * j)
    have hdrop : rules.drop j.toNat = rules[j.toNat] :: rules.drop (j.toNat + 1) :=
      List.drop_eq_getElem_cons hjl
    rcases h1 : ruleE p m (lo + Rule.size * j) (o + 3 * j) with e | ⟨u, m₁⟩
    · rw [h1] at hR1; rw [rulesGoE.k_parse_rule_d.none]
      intro hG hk; rw [hdrop, List.mapM_cons]; exact ErrClaim.bind_left (hR1 hG) hk
    rw [h1] at hR1
    obtain ⟨R1, R2, R3, R4, R5⟩ := hR1
    rw [rulesGoE.k_parse_rule_d.arm1]
    rw [hw1] at R3 R4
    have hj1 : (j + 1).toNat = j.toNat + 1 := L.toNat_add_of_lt _ _ (by simp; omega)
    have hL1 : LkR m₁ st := hL.frame R2 (by
      unfold topN; rw [R3 0 (.inl (by omega)), R2.size DLP]; exact hL.ptop)
    have hifl : m₁.arr64 IFL = m.arr64 IFL := R2.1 IFL (by decide) (by decide)
    have hI := rulesGo_ref p (G := G) a hl ho n m₁ (j + 1) hL1
      (fun k hk => (hRF k hk).congr hifl) (by rw [R2.size DLP]; exact hlo) hlo1 (by omega)
    rcases h2 : rulesGoE p n m₁ lo o l (j + 1) with e | ⟨u', m'⟩
    · rw [h2] at hI; rw [rulesGoE.k_ind_rules_go.none]
      intro hG hk; rw [hdrop, List.mapM_cons]
      refine ErrClaim.bind_right R1 (ErrClaim.bind_left ?_) hk
      rw [← hj1]; exact hI hG
    rw [h2] at hI
    obtain ⟨I1, I2, I3, I4⟩ := hI
    rw [rulesGoE.k_ind_rules_go.arm1]
    rw [hj1, Nat.mul_succ] at I2
    rw [hj1] at I3
    refine ⟨R2.trans I1, fun i hi => ?_, fun k hk hk' => ?_, I4.trans R5⟩
    · rw [I2 i (by omega), R3 i (by omega)]
    · by_cases hkj : k = j.toNat
      · subst hkj
        refine ⟨R1, fun P hP => R4 P (fun i hi => ?_)⟩
        rw [hP i hi, I2 _ (by omega)]
      · exact I3 k hk (by omega)

/-- What an ok `ind_rules` from `m` gives (slice `(lo, ln)`, memory `m'`): the twin's rules, a fresh
slice of 11-word rules. -/
abbrev RulesPost (st : StateD) (a : AState) (l : Word) (rules : List RuleRec) (m : Mem) (lo ln : Word)
    (m' : Mem) : Prop :=
  (rules.mapM (ConRon.Arena.Frontend.parseRuleD st)).run a = .ok (rules.map (fun ru => resOf (ConRon.Arena.Frontend.parseRuleD st ru) a), a) ∧
    PExt m m' ∧ lo.toNat = topN m DLP + 1 ∧ ln = l ∧
    topN m' DLP = topN m DLP + Rule.size.toNat * rules.length ∧ LkR m' st ∧
    ∀ P : Array Word, (∀ i, lo.toNat ≤ i → i < lo.toNat + Rule.size.toNat * rules.length →
      P[i]? = some (wd m' DLP i)) →
      decRules (aread P) lo.toNat ln.toNat = some (rules.map (fun ru => resOf (ConRon.Arena.Frontend.parseRuleD st ru) a))

/-- **`ind_rules`, both outcomes**: against the twin's rules (`mapM parseRuleD`). -/
theorem rules_ref (p : Prog) {G : Prop} {n : Nat} {m : Mem} {st : StateD} (a : AState) (hD : LkR m st)
    {o l : Word} {rules : List RuleRec} (hl : l.toNat = rules.length)
    (hRF : ∀ k (hk : k < rules.length), RuleF m (o.toNat + 3 * k) rules[k])
    (ho : o.toNat + 3 * rules.length < 2 ^ 63) :
    RefC G (rulesE p n m o l) (fun v => RulesPost st a l rules m v.1 v.2.1 v.2.2)
      (ErrClaim (rules.mapM (ConRon.Arena.Frontend.parseRuleD st)) a) := by
  have hps := hD.psize
  have hpt := hD.ptop
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [rulesE]
  by_cases hbig : 4294967296 ≤ l
  · rw [ite_eq_left hbig]; exact fun _ hk => absurd (by decide) hk
  rw [ite_eq_right hbig]
  have hl32 : l.toNat < 2 ^ 32 := Classical.byContradiction fun h' =>
    hbig (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  rcases h1 : allocW m DLP (Rule.size * l) with _ | ⟨lo1, m₁⟩
  · rw [liftE_none, rulesE.k_dind_alloc.none]; exact fun _ hk => absurd Err.cls_oob hk
  rw [liftE_some, rulesE.k_dind_alloc.arm1]
  have h11 : (Rule.size * l).toNat = Rule.size.toNat * rules.length := by
    have : Rule.size.toNat * l.toNat ≤ 64 * l.toNat := Nat.mul_le_mul_right _ Rule.size_le
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega), hl]
  obtain ⟨P1, P2, P3, P4, P5⟩ := allocP_facts hps hpt h1
  rw [h11] at P3 P4
  have hs1 : (m₁.arr64 DLP).size = (m.arr64 DLP).size := P1.size DLP
  have hL1 : LkR m₁ st := hD.frame P1.frame (by rw [P3, hs1]; omega)
  have hifl : m₁.arr64 IFL = m.arr64 IFL := P1.other IFL (by decide) (by decide)
  have hI := rulesGo_ref p (G := G) a hl ho n m₁ 0 hL1 (fun k hk => (hRF k hk).congr hifl)
    (by rw [hs1]; omega) (by omega) (by simp) (lo := lo1)
  rcases h2 : rulesGoE p n m₁ lo1 o l 0 with e | ⟨u, m₂⟩
  · rw [h2] at hI; rw [rulesE.k_ind_rules_go.none]
    intro hG hk; have := hI hG hk; simpa using this
  rw [h2] at hI
  rw [rulesE.k_ind_rules_go.arm1, RefC_ok]
  dsimp only
  obtain ⟨I1, I2, I3, I4⟩ := hI
  simp only [UInt64.toNat_zero, Nat.mul_zero, Nat.add_zero] at I2 I3
  have ht2 : topN m₂ DLP = topN m DLP + Rule.size.toNat * rules.length := by
    unfold topN; rw [I2 0 (.inl (by omega))]; exact P3
  have hrun : ∀ ru ∈ rules, (ConRon.Arena.Frontend.parseRuleD st ru).run a = .ok (resOf (ConRon.Arena.Frontend.parseRuleD st ru) a, a) := by
    intro ru hru
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hru
    exact (I3 k hk (Nat.zero_le _)).1
  refine ⟨mapM_run _ _ a rules hrun, ⟨P1.frame.trans I1, by omega, fun i h1 h2 => ?_, I4.trans P1.bytes⟩,
    P2, rfl, ht2, hL1.frame I1 (by rw [ht2, I1.size DLP, hs1]; omega), fun P hP => ?_⟩
  · rw [I2 i (.inl (by omega)), P1.keep i h1 h2]
  · unfold decRules
    rw [hl]
    rw [L.Arena.mapM_some_of _ (fun j => if hj : j < rules.length then resOf (ConRon.Arena.Frontend.parseRuleD st rules[j]) a else default)
      _ (fun j hj => by
        have hj' := List.mem_range.mp hj
        rw [dite_eq_left hj']
        have hS : Rule.size.toNat * j + Rule.size.toNat ≤ Rule.size.toNat * rules.length := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj'
        exact (I3 j hj' (Nat.zero_le _)).2 P (fun i hi => hP _ (by omega) (by omega)))]
    congr 1
    exact range_map_eq rules _ _ (fun j hj => by rw [dite_eq_left hj])

/-! ## The recursor record -/

/-- The twin's constant of a recursor record (`installIndD`'s `recs`). -/
def recT (st : StateD) (r : IndRecRec) : AM IConstantInfo := do
  let rules ← r.rules.mapM (ConRon.Arena.Frontend.parseRuleD st)
  pure (IConstantInfo.recInfo (← parseCVD st r.cv)
    (r.numParams + r.numMotives + r.numMinors + r.numIndices)
    (r.numParams + r.numMotives + r.numMinors) r.k rules)

/-- **A `recInfo` record's layout**: the kind word, the constant value, then the five fields in
order (the rules' slice: offset word, length word). -/
theorem rec_layout : 0 < CI.cv.toNat ∧ CI.cv.toNat + CV.size.toNat ≤ CI.recMajor.toNat ∧
    CI.recMajor.toNat < CI.recPrefix.toNat ∧ CI.recPrefix.toNat < CI.recRulesOff.toNat ∧
    CI.recRulesLen.toNat = CI.recRulesOff.toNat + 1 ∧ CI.recRulesLen.toNat < CI.recIsK.toNat ∧
    CI.recIsK.toNat < CI.recSize.toNat ∧ CI.recSize.toNat ≤ 128 := by
  simp [CI.cv, CV.size, CI.recMajor, CI.recPrefix, CI.recRulesOff, CI.recRulesLen, CI.recIsK,
    CI.recSize]

/-- `ind_rec`'s own stores write only the record's words after the constant value. -/
theorem recTailM_out (m : Mem) (q r lo ln : Word) (hq : q.toNat + CI.recSize.toNat < 2 ^ 64) (j : Nat)
    (hj : j < q.toNat + CI.recMajor.toNat ∨ q.toNat + CI.recSize.toNat ≤ j) :
    wd (recTailM m q r lo ln) DLP j = wd m DLP j := by
  obtain ⟨-, -, o1, o2, o3, o4, o5, -⟩ := rec_layout
  have e : ∀ f : Word, CI.recMajor.toNat ≤ f.toNat → f.toNat < CI.recSize.toNat → (q + f).toNat ≠ j :=
    fun f h1 hf => by rw [fld_toNat hf hq]; omega
  unfold recTailM
  rw [wd_set_ne _ _ _ _ _ (e _ (by omega) (by omega)), wd_set_ne _ _ _ _ _ (e _ (by omega) (by omega)),
    wd_set_ne _ _ _ _ _ (e _ (by omega) (by omega)), wd_set_ne _ _ _ _ _ (e _ (by omega) (by omega)),
    wd_set_ne _ _ _ _ _ (e _ (by omega) (by omega))]

theorem recTailM_frame (m : Mem) (q r lo ln : Word) : MemFrame [DLP] [] m (recTailM m q r lo ln) := by
  unfold recTailM
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  refine MemFrame.trans ?_ (MemFrame.set64 _ DLP (by decide) _ _)
  exact MemFrame.set64 _ DLP (by decide) _ _

/-- **`ind_rec`, both outcomes**: against the twin's recursor constant (its rules, then its
constant value). -/
theorem recR_ref {p : Prog} (hAL : IndApplyLookups p) (hII : IndInstallLookups p) {b : ByteArray}
    (hb : b.size < 2 ^ 63) (n : Nat) {m : Mem} {st : StateD} (a : AState) (hD : LkR m st)
    (hm : m.arr8 IN = b.data) {r : Word} {rc : IndRecRec} (hF : RecF b m r.toNat rc)
    (hr : r.toNat + 13 < 2 ^ 63) (hIFL : topN m IFL < 2 ^ 62) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (recRE p n m r)
      (fun v => InstPost (recT st rc) st a m v.1 v.2) (ErrClaim (recT st rc) a) := by
  have hps := hD.psize
  have hpt := hD.ptop
  obtain ⟨cvF, fK, fI, fMi, fMo, fP, fL, fO1, fO2, fR, -⟩ := hF
  obtain ⟨n0, l0, y0⟩ := cvF
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [recRE]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := rec_layout
  have := CV.size_pos; have := Rule.size_pos
  rcases h1 : allocW m DLP CI.recSize with _ | ⟨q1, m₁⟩
  · rw [liftE_none, recRE.k_dind_alloc.none]; exact fun _ hk => absurd Err.cls_oob hk
  rw [liftE_some, recRE.k_dind_alloc.arm1]
  simp only [DIND, Mem.arr64_set64_ne _ _ _ _ _ (show (IFR : TieredArray) ≠ DLP by decide)]
  have hpr : recT st rc = (rc.rules.mapM (ConRon.Arena.Frontend.parseRuleD st) >>= fun rules =>
      parseCVD st rc.cv >>= fun cv => pure (IConstantInfo.recInfo cv
        (rc.numParams + rc.numMotives + rc.numMinors + rc.numIndices)
        (rc.numParams + rc.numMotives + rc.numMinors) rc.k rules)) := rfl
  obtain ⟨P1, P2, P3, P4, P5⟩ := allocP_facts hps hpt h1
  have hifr : m₁.arr64 IFR = m.arr64 IFR := P1.other IFR (by decide) (by decide)
  have hifl : m₁.arr64 IFL = m.arr64 IFL := P1.other IFL (by decide) (by decide)
  have hsm1 : (m₁.arr64 DLP).size = (m.arr64 DLP).size := P1.size DLP
  have Pq : PExt m (m₁.set64 DLP q1 5) := P1.set q1 5 (by omega) (by omega)
  have hs1 : ((m₁.set64 DLP q1 5).arr64 DLP).size = (m.arr64 DLP).size := Pq.size DLP
  have ht1 : topN (m₁.set64 DLP q1 5) DLP = topN m DLP + CI.recSize.toNat := by
    rw [← P3]; unfold topN; rw [wd_set_ne _ _ _ _ _ (by omega)]
  have hL1 : LkR (m₁.set64 DLP q1 5) st := hD.frame Pq.frame (by rw [ht1, hs1]; omega)
  have r9 : rdW (m₁.arr64 IFR) (r + 9) = wd m IFR (r.toNat + 9) := by
    rw [hifr, rdW_wdI _ _ _ _ (by simp; omega)]; rfl
  have r10 : rdW (m₁.arr64 IFR) (r + 10) = wd m IFR (r.toNat + 10) := by
    rw [hifr, rdW_wdI _ _ _ _ (by simp; omega)]; rfl
  rw [r9, r10]
  have hifl1 : (m₁.set64 DLP q1 5).arr64 IFL = m.arr64 IFL := Pq.other IFL (by decide) (by decide)
  have hQ := rules_ref p (G := closedNV p _root_.L.Checker.nvFns = true) (n := n) a hL1 fL
    (fun k hk => (fR k hk).congr hifl1) (by omega)
  rcases h2 : rulesE p n (m₁.set64 DLP q1 5) (wd m IFR (r.toNat + 9)) (wd m IFR (r.toNat + 10))
    with e | ⟨lo, ln, m₃⟩
  · rw [h2] at hQ; rw [recRE.k_ind_rules.none]
    intro hG hk; rw [hpr]; exact ErrClaim.bind_left (hQ hG) hk
  rw [h2] at hQ
  rw [recRE.k_ind_rules.arm1]
  obtain ⟨Q1, Q2, Q3, Q4, Q5, Q6, Q7⟩ := hQ
  dsimp only at Q4
  subst Q4
  have hifr3 : m₃.arr64 IFR = m.arr64 IFR := by
    rw [Q2.other IFR (by decide) (by decide), Pq.other IFR (by decide) (by decide)]
  have s0 : rdW (m₃.arr64 IFR) r = wd m IFR r.toNat := by rw [hifr3]; rfl
  have s1 : rdW (m₃.arr64 IFR) (r + 1) = wd m IFR (r.toNat + 1) := by
    rw [hifr3, rdW_wdI _ _ _ _ (by simp; omega)]; rfl
  have s2 : rdW (m₃.arr64 IFR) (r + 2) = wd m IFR (r.toNat + 2) := by
    rw [hifr3, rdW_wdI _ _ _ _ (by simp; omega)]; rfl
  rw [s0, s1, s2]
  have hq1 : (q1 + CI.cv).toNat = q1.toNat + CI.cv.toNat := L.toNat_add_of_lt _ _ (by omega)
  have ht3 : topN m₃ DLP = topN m DLP + CI.recSize.toNat + Rule.size.toNat * rc.rules.length := by
    rw [Q5, ht1]
  have hs3 : (m₃.arr64 DLP).size = (m.arr64 DLP).size := by rw [Q2.size DLP, hs1]
  have hC := cv_ref hAL hII hb n a Q6 (by rw [Q2.bytes, Pq.bytes]; exact hm) n0.1 y0.1 l0 (by omega)
    (by rw [hq1, ht3]; omega) (q := q1 + CI.cv) (cv := rc.cv)
  rcases h3 : cvE p n m₃ (q1 + CI.cv) (wd m IFR r.toNat) (wd m IFR (r.toNat + 1)) (wd m IFR (r.toNat + 2))
    with e | ⟨u, m₄⟩
  · rw [h3] at hC; rw [recRE.k_ind_cv.none]
    intro hG hk; rw [hpr]; exact ErrClaim.bind_right Q1 (ErrClaim.bind_left (hC hG)) hk
  rw [h3] at hC
  obtain ⟨cvp, C1, C2, C2b, C3, C3', C4, C5, C6⟩ := hC
  rw [recRE.k_ind_cv.arm1, RefC_ok]
  simp only [DIND, Mem.arr64_set64_ne _ _ _ _ _ (show (IFR : TieredArray) ≠ DLP by decide)]
  show InstPost (recT st rc) st a m q1 (recTailM m₄ q1 r lo (wd m IFR (r.toNat + 10)))
  unfold InstPost
  have hrun : (recT st rc).run a = .ok (.recInfo cvp (rc.numParams + rc.numMotives + rc.numMinors + rc.numIndices)
      (rc.numParams + rc.numMotives + rc.numMinors) rc.k (rc.rules.map fun ru =>
        resOf (ConRon.Arena.Frontend.parseRuleD st ru) a), a) := by
    unfold recT; rw [run_bind _ _ a _ Q1, run_bind _ _ a _ C1]; rfl
  rw [resOf_eq hrun]
  have hs4 : (m₄.arr64 DLP).size = (m.arr64 DLP).size := by rw [C2.size DLP, hs3]
  have ht4 : topN m₄ DLP = topN m DLP + CI.recSize.toNat + Rule.size.toNat * rc.rules.length +
      rc.cv.levelParams.length := by
    rw [C3, ht3]
  have hc0 : ∀ i, (i < q1.toNat + CI.recMajor.toNat ∨ q1.toNat + CI.recSize.toNat ≤ i) →
      wd (recTailM m₄ q1 r lo (wd m IFR (r.toNat + 10))) DLP i = wd m₄ DLP i :=
    fun i hi => recTailM_out _ _ _ _ _ (by omega) i hi
  have ht5 : topN (recTailM m₄ q1 r lo (wd m IFR (r.toNat + 10))) DLP = topN m₄ DLP := by
    unfold topN; rw [hc0 0 (by omega)]
  have hfr := Pq.frame.trans (Q2.frame.trans (C2.trans (recTailM_frame m₄ q1 r lo (wd m IFR (r.toNat + 10)))))
  have hsz5 : ((recTailM m₄ q1 r lo (wd m IFR (r.toNat + 10))).arr64 DLP).size = (m.arr64 DLP).size := by
    rw [(recTailM_frame m₄ q1 r lo _).size DLP, hs4]
  refine ⟨hrun, ⟨hfr, by rw [ht5, ht4]; omega, fun i h1 h2 => ?_,
    C2b.trans (Q2.bytes.trans Pq.bytes)⟩, P2, ?_, ?_⟩
  · rw [hc0 i (by omega), C4 i h1 (by omega), Q2.keep i h1 (by omega), Pq.keep i h1 h2]
  · exact hD.frame hfr (by rw [ht5, hsz5, ← hs4]; exact C3')
  · intro P hP
    have hifr4 : m₄.arr64 IFR = m.arr64 IFR := by rw [C2.1 IFR (by decide) (by decide), hifr3]
    have htop : topN (recTailM m₄ q1 r lo (wd m IFR (r.toNat + 10))) DLP =
        topN m DLP + CI.recSize.toNat + Rule.size.toNat * rc.rules.length + rc.cv.levelParams.length := by
      rw [ht5, ht4]
    have g0 : P[q1.toNat]? = some 5 := by
      rw [hP.get (Nat.le_refl _) (by omega), hc0 _ (by omega), C4 _ (by omega) (by omega),
        Q2.keep _ (by omega) (by omega), wd_set_eq _ _ _ _ _ rfl (by omega)]
    have gcv : decCV (aread P) (q1.toNat + CI.cv.toNat) = some cvp := by
      rw [← hq1]
      exact C6 (aread P) (fun i hi => by rw [aread_apply, hP.get (by omega) (by omega), hc0 i (by omega)])
    have gru : decRules (aread P) lo.toNat (wd m IFR (r.toNat + 10)).toNat =
        some (rc.rules.map fun ru => resOf (ConRon.Arena.Frontend.parseRuleD st ru) a) :=
      Q7 P (fun i h1 h2 => by
        rw [hP.get (by omega) (by omega), hc0 i (by omega), C5 i (by omega) (by omega)])
    have hq64 : q1.toNat + CI.recSize.toNat < 2 ^ 64 := by omega
    have e5 := fld_toNat (q := q1) (f := CI.recMajor) (by omega) hq64
    have e6 := fld_toNat (q := q1) (f := CI.recPrefix) (by omega) hq64
    have e7 := fld_toNat (q := q1) (f := CI.recRulesOff) (by omega) hq64
    have e8 := fld_toNat (q := q1) (f := CI.recRulesLen) (by omega) hq64
    have e9 := fld_toNat (q := q1) (f := CI.recIsK) (by omega) hq64
    have hsz : q1.toNat + CI.recSize.toNat ≤ (m₄.arr64 DLP).size := by omega
    have g5 : P[q1.toNat + CI.recMajor.toNat]? = some (wd m IFR (r.toNat + 8) + wd m IFR (r.toNat + 7) +
        wd m IFR (r.toNat + 6) + wd m IFR (r.toNat + 5)) := by
      rw [hP.get (by omega) (by omega)]
      unfold recTailM
      rw [wd_set_ne _ _ _ _ _ (by omega), wd_set_ne _ _ _ _ _ (by omega), wd_set_ne _ _ _ _ _ (by omega),
        wd_set_ne _ _ _ _ _ (by omega), wd_set_eq _ _ _ _ _ e5 (by omega), hifr4, rdW_wdI _ _ _ _ (by simp; omega),
        rdW_wdI _ _ _ _ (by simp; omega), rdW_wdI _ _ _ _ (by simp; omega), rdW_wdI _ _ _ _ (by simp; omega)]
      rfl
    have g6 : P[q1.toNat + CI.recPrefix.toNat]? = some (wd m IFR (r.toNat + 8) + wd m IFR (r.toNat + 7) +
        wd m IFR (r.toNat + 6)) := by
      rw [hP.get (by omega) (by omega)]
      unfold recTailM
      rw [wd_set_ne _ _ _ _ _ (by omega), wd_set_ne _ _ _ _ _ (by omega), wd_set_ne _ _ _ _ _ (by omega),
        wd_set_eq _ _ _ _ _ e6 (by simp only [L.Mem.size64_set64]; omega), hifr4, rdW_wdI _ _ _ _ (by simp; omega),
        rdW_wdI _ _ _ _ (by simp; omega), rdW_wdI _ _ _ _ (by simp; omega)]
      rfl
    have g7 : P[q1.toNat + CI.recRulesOff.toNat]? = some lo := by
      rw [hP.get (by omega) (by omega)]
      unfold recTailM
      rw [wd_set_ne _ _ _ _ _ (by omega), wd_set_ne _ _ _ _ _ (by omega),
        wd_set_eq _ _ _ _ _ e7 (by simp only [L.Mem.size64_set64]; omega)]
    have g8 : P[q1.toNat + CI.recRulesLen.toNat]? = some (wd m IFR (r.toNat + 10)) := by
      rw [hP.get (by omega) (by omega)]
      unfold recTailM
      rw [wd_set_ne _ _ _ _ _ (by omega),
        wd_set_eq _ _ _ _ _ e8 (by simp only [L.Mem.size64_set64]; omega)]
    have g9 : P[q1.toNat + CI.recIsK.toNat]? = some (wd m IFR (r.toNat + 4)) := by
      rw [hP.get (by omega) (by omega)]
      unfold recTailM
      rw [wd_set_eq _ _ _ _ _ e9 (by simp only [L.Mem.size64_set64]; omega), hifr4,
        rdW_wdI _ _ _ _ (by simp; omega)]
      rfl
    have a3 : (wd m IFR (r.toNat + 8) + wd m IFR (r.toNat + 7) + wd m IFR (r.toNat + 6)).toNat =
        rc.numParams + rc.numMotives + rc.numMinors := by
      rw [UInt64.toNat_add, UInt64.toNat_add, fP.1, fMo.1, fMi.1]
      have := fP.2; have := fMo.2; have := fMi.2
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have a4 : (wd m IFR (r.toNat + 8) + wd m IFR (r.toNat + 7) + wd m IFR (r.toNat + 6) +
        wd m IFR (r.toNat + 5)).toNat = rc.numParams + rc.numMotives + rc.numMinors + rc.numIndices := by
      rw [UInt64.toNat_add, a3, fI.1]
      have := fP.2; have := fMo.2; have := fMi.2; have := fI.2
      rw [Nat.mod_eq_of_lt (by omega)]
    have a9 : (wd m IFR (r.toNat + 4) != 0) = rc.k := by
      rw [fK]; cases rc.k <;> decide
    exact decCI_recInfo_iff.mpr ⟨by simp [nat?, g0], gcv, by simp [nat?, g5, a4],
      by simp [nat?, g6, a3], by simp [bool?, g9, a9], _, _, by simp [nat?, g7], by simp [nat?, g8], gru⟩

end L.Front.Ind
