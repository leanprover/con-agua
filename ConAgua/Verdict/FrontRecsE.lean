module

public import ConAgua.Verdict.FrontE
public import ConRon.Bridge.Frontend.Lines
public import ConAgua.Front.IndValidTwin
public import ConAgua.Verdict.FrontOrderE
public import ConAgua.Arena.GrindAttr
public import ConAgua.L.GrindAttr
public import ConAgua.L.ModelGen
import ConAgua.Front.IndApplyRefine
import ConAgua.Arena.AddWord

@[expose] public section

/-!
# The recursor checks of `validateIndD`, twin side

The recursor checks are `validateIndD`'s last loop. Every abort of `vi_rec`/`vi_rec_idx` is an
`.invalid` of the twin (class `1`): a recursor record whose counts, `k` or indices disagree with
the block's (`RecFail`, `RecsFail`, `IndApplyRefine7.lean`, where `rec_ref`, `recsGo_ref` and
`recs_ref` are). Here: from the facts of the validation before its recursor loop (`VFactsR`) and
`RecsFail`, `validateIndD` returns an `.invalid` verdict (`validateIndD_recsFail`).
-/

open L.Arena
open ConRon.Arena
open Std.WP
open scoped Lean.Order
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec)

set_option experimental.vcgen true

namespace L.Front.Ind

/-! ## The twin side -/

/-- The names the parse state binds read back (the messages' `readName`). -/
def NamesReadR (st : StateD) (a : AState) : Prop :=
  ∀ i h, (st.name i).run a = .ok (h, a) → ∃ x, (readName h).run a = .ok (x, a)

/-- The prefix of a `str` name node reads back. -/
def ViewReadR (a : AState) : Prop :=
  ∀ h T s, (viewN h).run a = .ok (.str T s, a) → ∃ x, (readName T).run a = .ok (x, a)

/-- The facts of the validation before its recursor loop: `VFacts` without the recursors. -/
abbrev VFactsR (st : StateD) (a : AState) (tys : List IndTypeRec) (cts : List IndCtorRec)
    (TN : List NIdx) (TT : List EIdx) (LS : List (List NIdx)) (CN : List NIdx) (fuel nPd : Nat)
    (ordered : List (IndCtorRec × NIdx)) : Prop :=
  VFacts st a tys cts [] TN TT LS CN fuel nPd ordered

/-- A read-only `forIn` that yields before index `j` and is done at `j`. -/
theorem forIn_doneR {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) :
    ∀ (xs : List α) (S : Nat → β) (j : Nat) (hj : j < xs.length) (b : β),
    (∀ i (hi : i < j), (f (xs[i]'(by omega)) (S i)).run a = .ok (.yield (S (i + 1)), a)) →
    (f xs[j] (S j)).run a = .ok (.done b, a) →
    (forIn xs (S 0) f).run a = .ok (b, a)
  | [], _, _, hj, _, _, _ => absurd hj (by simp)
  | x :: xs, S, j, hj, b, h, hd => by
    rw [List.forIn_cons]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hd
      rw [run_bind _ _ a _ hd]; rfl
    | succ j =>
      have h0 := h 0 (by omega)
      simp only [List.getElem_cons_zero] at h0
      rw [run_bind _ _ a _ h0]
      have := forIn_doneR f a xs (fun i => S (i + 1)) j (by simp at hj; omega) b
        (fun i hi => by have := h (i + 1) (by omega); simpa using this) (by simpa using hd)
      simpa using this

theorem forIn_doneR' {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) (xs : List α)
    (init : β) (S : Nat → β) (h0 : S 0 = init) (j : Nat) (hj : j < xs.length) (b : β)
    (h : ∀ i (hi : i < j), (f (xs[i]'(by omega)) (S i)).run a = .ok (.yield (S (i + 1)), a))
    (hd : (f xs[j] (S j)).run a = .ok (.done b, a)) :
    (forIn xs init f).run a = .ok (b, a) := by
  subst h0; exact forIn_doneR f a xs S j hj b h hd


/-- A bind of read-only runs, through existentials. -/
theorem run_bind_exR {α β : Type} {x : AM α} {f : α → AM β} {a : AState} {P : α → Prop}
    {Q : β → Prop} (hx : ∃ y, x.run a = .ok (y, a) ∧ P y)
    (hf : ∀ y, P y → ∃ z, (f y).run a = .ok (z, a) ∧ Q z) :
    ∃ z, (x >>= f).run a = .ok (z, a) ∧ Q z := by
  obtain ⟨y, h1, h2⟩ := hx
  obtain ⟨z, h3, h4⟩ := hf y h2
  exact ⟨z, by rw [run_bind _ _ a _ h1]; exact h3, h4⟩

/-- `forIn_doneR'`, through existentials. -/
theorem forIn_done_exR {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) (xs : List α)
    (init : β) (S : Nat → β) (h0 : S 0 = init) (j : Nat) (hj : j < xs.length) (P : β → Prop)
    (h : ∀ i (hi : i < j), (f (xs[i]'(by omega)) (S i)).run a = .ok (.yield (S (i + 1)), a))
    (hd : ∃ z, (f xs[j] (S j)).run a = .ok (z, a) ∧ ∃ b, z = .done b ∧ P b) :
    ∃ b, (forIn xs init f).run a = .ok (b, a) ∧ P b := by
  obtain ⟨z, h1, b, rfl, h2⟩ := hd
  exact ⟨b, forIn_doneR' f a xs init S h0 j hj b h h1, h2⟩

theorem exSwap {β : Type} {x : AM β} {a : AState} {Q : β → Prop}
    (h : ∃ z, x.run a = .ok (z, a) ∧ Q z) : ∃ z, Q z ∧ x.run a = .ok (z, a) := by
  obtain ⟨z, h1, h2⟩ := h; exact ⟨z, h2, h1⟩

theorem exInv_of {α : Type} {X : AM (RecordVerdict ⊕ α)} {a : AState}
    (h : ∃ z, X.run a = .ok (z, a) ∧ ∃ w, z = .inl (.invalid w)) :
    ∃ w, X.run a = .ok (.inl (.invalid w), a) := by
  obtain ⟨z, h1, w, rfl⟩ := h; exact ⟨w, h1⟩

/-- The verdict a failing recursor loop leaves in its state. -/
def LoopInv (s : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat) × Unit) : Prop :=
  ∃ w, s.1 = some (.inl (.invalid w))

set_option hygiene false in
/-- The recursor loop of `validateIndD`, stopping at the failing record. -/
macro "recsfail_tac" : tactic => `(tactic| (
  rw [hnest, ite_eq_right Bool.false_ne_true]
  obtain ⟨j, hj, hpre, hfc0⟩ := hF
  refine StopsV.bind (P := LoopInv) ?_ ?_
  rotate_left
  · rintro ⟨o, u⟩ ⟨w, hw⟩
    try simp only at hw
    subst hw
    exact .inl ⟨_, ⟨w, rfl⟩, rfl⟩
  refine StopsV.loop' _ a _ _
    (fun _ => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)), ())) rfl j hj _ ?rstep ?rdone
  case rstep =>
    intro j hj
    obtain ⟨rn, hrn, h1, h2, h3, v, hv, hin⟩ := hpre j hj
    rw [run_bind _ _ a _ hrn]
    simp only [h1, h2, h3, beq_self_eq_true, ite_true]
    all_goals
      rw [run_bind _ _ a _ hv]
      rcases v with _ | ⟨T, sv⟩ | ⟨T, nv⟩
      · rfl
      · by_cases hsv : sv = "rec"
        · subst hsv
          try simp only []
          rw [run_bind _ _ a _ (forIn_yield' _ a _ _
            (fun _ => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)), ())) rfl ?_)]
          · rfl
          · intro j' hj'
            simp only [List.getElem_zip]
            have hj2 := hj'
            rw [List.length_zip] at hj2
            have hj1 : j' < TN.length := by omega
            by_cases hT : TN[j']'hj1 = T
            · obtain ⟨o, ho, hon⟩ := hin T rfl j' (by omega) (by omega) hT
              simp only [hT, beq_self_eq_true, ite_true]
              rw [run_bind _ _ a _ ho]
              cases o with
              | none => rfl
              | some x =>
                have hW := Nat.lt_trans (hon x rfl ▸ piSortTeleLen?_lt _ _ _ _ _ ho) hV.fuelW
                simp only [L.Arena.addWord_of_lt hW, pure_bind, hon x rfl, beq_self_eq_true, ite_true]; rfl
            · simp only [hT, beq_iff_eq, ite_false]
              rfl
        · split
          · rename_i heq
            simp only [NNodeView.str.injEq] at heq
            exact absurd heq.2 hsv
          · rfl
      · rfl
  case rdone =>
    try simp only []
    unfold StopsV
    rcases hfc0 with ⟨ce, hce, hcl⟩ | ⟨rn, hrn, hfc⟩
    · exact .inr ⟨ce, run_bind_err' hce _, hcl⟩
    left
    apply exSwap
    rw [run_bind _ _ a _ hrn]
    obtain ⟨xr, hxr⟩ := hRN _ _ hrn
    rcases hfc with hp | ⟨hp, hm | ⟨hm, hn | ⟨hn, T, hv, jj, hjj, hjj', hpre2, hT, kk, hk2, hne⟩⟩⟩
    · rw [ite_eq_right (by simpa using hp)]
      rw [run_bind _ _ a _ hxr]; exact ⟨_, rfl, _, rfl, _, rfl⟩
    · rw [ite_eq_left (by simpa using hp), ite_eq_right (by simpa using hm)]
      rw [run_bind _ _ a _ hxr]; exact ⟨_, rfl, _, rfl, _, rfl⟩
    · rw [ite_eq_left (by simpa using hp), ite_eq_left (by simpa using hm), ite_eq_right (by simpa using hn)]
      rw [run_bind _ _ a _ hxr]; exact ⟨_, rfl, _, rfl, _, rfl⟩
    · rw [ite_eq_left (by simpa using hp), ite_eq_left (by simpa using hm), ite_eq_left (by simpa using hn)]
      obtain ⟨xT, hxT⟩ := hRV _ _ _ hv
      all_goals
        rw [run_bind _ _ a _ hv]
        try simp only []
        refine run_bind_exR (P := LoopInv) ?_ ?_
        rotate_left
        · rintro ⟨o, u⟩ ⟨w, hw⟩
          try simp only at hw
          subst hw
          exact ⟨_, rfl, _, rfl, ⟨w, rfl⟩⟩
        refine forIn_done_exR _ a _ _
          (fun _ => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)), ())) rfl jj
          (by rw [List.length_zip]; omega) _ ?_ ?_
        · intro j' hj'
          simp only [List.getElem_zip]
          by_cases hT' : TN[j']'(by omega) = T
          · obtain ⟨o, ho, hon⟩ := hpre2 j' hj' hT'
            simp only [hT', beq_self_eq_true, ite_true]
            rw [run_bind _ _ a _ ho]
            cases o with
            | none => rfl
            | some x =>
              have hW := Nat.lt_trans (hon x rfl ▸ piSortTeleLen?_lt _ _ _ _ _ ho) hV.fuelW
              simp only [L.Arena.addWord_of_lt hW, pure_bind, hon x rfl, beq_self_eq_true, ite_true]; rfl
          · simp only [hT', beq_iff_eq, ite_false]
            rfl
        · simp only [List.getElem_zip, hT, beq_self_eq_true, ite_true]
          rw [run_bind _ _ a _ hk2]
          simp only [L.Arena.addWord_of_lt (hrW _ (List.getElem_mem hj)), pure_bind]
          rw [ite_eq_right (by simpa using hne)]
          rw [run_bind _ _ a _ hxr, run_bind _ _ a _ hxT]
          exact ⟨_, rfl, _, rfl, _, rfl⟩))

theorem validateIndD_recsFail {st : StateD} {a : AState} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} {TN : List NIdx} {TT : List EIdx} {LS : List (List NIdx)} {CN : List NIdx}
    {fuel nPd : Nat} {ordered : List (IndCtorRec × NIdx)}
    (hV : VFactsR st a tys cts TN TT LS CN fuel nPd ordered)
    (hnest : (tys.any fun x => x.numNested != 0) = false)
    (hF : RecsFail st a TN TT nPd tys.length ordered.length fuel rcs)
    (hRN : NamesReadR st a) (hRV : ViewReadR a)
    (hAR : ∀ r ∈ rcs, (r.all.mapM st.name).run a = .ok (TN, a))
    (hrW : ∀ r ∈ rcs, nPd + r.numIndices < 2 ^ 64) :
    StopsV (ConRon.Arena.Frontend.validateIndD st tys cts rcs) a
      (fun z => ∃ w, z = .inl (.invalid w)) := by
  unfold ConRon.Arena.Frontend.validateIndD
  simp only [hV.safe, hV.flags, Bool.false_eq_true, ite_false]
  rw [← hV.np1, ite_eq_left hV.np2]
  unfold StopsV
  rw [run_bind _ _ a _ hV.tn, run_bind _ _ a _ (allMismatchD_none hV.allT hAR),
    run_bind _ _ a _ hV.tt, run_bind _ _ a _ hV.ls, run_bind _ _ a _ hV.cn]
  rw [ite_eq_left hV.nodup]
  simp only [hV.flen, beq_self_eq_true, ite_true]
  rw [run_bind _ _ a _ (storeFuel_run a), hV.hfuel]
  rw [run_bind _ _ a _ (forIn_yield' _ a _ _ (fun i => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)),
    (ordered.take (fpos LS i)).toArray)) ?h0 ?hstep)]
  case h0 => simp [fpos]
  case hstep =>
    intro i hi
    simp only [List.getElem_zip]
    rw [run_bind _ _ a _ (forIn_yield' _ a _ _ (fun c => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)),
      (ordered.take (fpos LS i + c)).toArray, c)) ?i0 ?istep)]
    case i0 => simp
    case istep =>
      intro c hc
      have hi' : i < LS.length := by simp at hi; omega
      have hiT : i < TN.length := by simp at hi; omega
      obtain ⟨k, hp, hord, hk, hfold, hcidx, hind, cty, hcty, htele⟩ := hV.order i hi' c hc
      have hck : cts[k]! = cts[k] := getElem!_pos cts k hk
      rw [hck] at hord
      have hTNi : TN[i]! = TN[i] := getElem!_pos TN i hiT
      rw [hTNi] at hind hord
      have hA : cts.toArray[k]? = some cts[k] := by simp [hk]
      have hpush : (ordered.take (fpos LS i + c)).toArray.push (cts[k], TN[i]) =
          (ordered.take (fpos LS i + (c + 1))).toArray := by
        rw [← hord, take_push _ _ hp, Nat.add_assoc]
      simp only [hfold, hA]
      have hW : nPd + cts[k].numFields < 2 ^ 64 := by
        have := indPiTeleLen_lt _ _ _ _ _ htele; have := hV.fuelW; omega
      simp only [L.Arena.addWord_of_lt hW, pure_bind]
      cases hci : cts[k].cidx <;> cases hiw : cts[k].induct
      · simp only [run_bind _ _ a _ hcty, run_bind _ _ a _ htele, beq_self_eq_true, ite_true, hpush]; rfl
      · simp only [run_bind _ _ a _ (hind _ hiw), beq_self_eq_true, ite_true,
          run_bind _ _ a _ hcty, run_bind _ _ a _ htele, hpush]; rfl
      · simp only [hcidx _ hci, beq_self_eq_true, ite_true, run_bind _ _ a _ hcty,
          run_bind _ _ a _ htele, hpush]; rfl
      · simp only [hcidx _ hci, run_bind _ _ a _ (hind _ hiw), beq_self_eq_true, ite_true,
          run_bind _ _ a _ hcty, run_bind _ _ a _ htele, hpush]; rfl
    have hi' : i < LS.length := by simp at hi; omega
    simp only [fpos_succ LS i hi']
    rfl
  have hzl : (TN.zip LS).length = LS.length := by simp [hV.tnlen, hV.lslen]
  have htk : ordered.take (fpos LS LS.length) = ordered := by
    rw [fpos_full, hV.flen, ← hV.ordlen, List.take_length]
  simp only [hzl, htk]
  show StopsV _ a _
  recsfail_tac

end L.Front.Ind
