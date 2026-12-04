module

public import ConAgua.Front.IndApplyRefine7
public import ConAgua.Front.IndApplyRefine5
public import Std.Tactic.BVDecide.Normalize.Prop
import ConAgua.Front.IndApplyRefine
import ConAgua.Arena.AddWord

@[expose] public section

/-!
# `validateIndD` from clean facts

`validateIndD_ok`: the twin's validation of an inductive block succeeds with `.inr (ordered, nPd)`
from facts about its pieces (`VFacts`): the lookups' results, the order's per-constructor checks
(`CtorOK`), `kExpected?`'s value, the recursors' checks (`RecOK`). No L here: the facts are
established from the L models in `IndApplyRefine9.lean`.
-/

open L.Arena
open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec)


namespace L.Front.Ind

/-- The position of type `i`'s first constructor in the flattened list. -/
def fpos (LS : List (List NIdx)) (i : Nat) : Nat := ((LS.take i).map List.length).sum

/-- **What the validation's pieces return.** -/
structure VFacts (st : StateD) (a : AState) (tys : List IndTypeRec) (cts : List IndCtorRec)
    (rcs : List IndRecRec) (TN : List NIdx) (TT : List EIdx) (LS : List (List NIdx))
    (CN : List NIdx) (fuel nPd : Nat) (ordered : List (IndCtorRec × NIdx)) : Prop where
  safe : (tys.any fun x => x.isUnsafe) = false
  flags : blockFlagsErrD tys = none
  np1 : nPd = (tys.map fun x => x.numParams).head?.getD 0
  np2 : ((tys.map fun x => x.numParams).all fun x => x == nPd) = true
  tn : (tys.mapM fun t : IndTypeRec => st.name t.cv.name).run a = .ok (TN, a)
  allT : ∀ t ∈ tys, (t.all.mapM st.name).run a = .ok (TN, a)
  allR : ∀ r ∈ rcs, (r.all.mapM st.name).run a = .ok (TN, a)
  tt : (tys.mapM fun t : IndTypeRec => getDeclD st t.cv.type).run a = .ok (TT, a)
  ls : (tys.mapM fun t : IndTypeRec => t.ctors.mapM st.name).run a = .ok (LS, a)
  cn : (cts.mapM fun c : IndCtorRec => st.name c.cv.name).run a = .ok (CN, a)
  nodup : LS.flatten.Nodup
  flen : LS.flatten.length = cts.length
  hfuel : a.store.nodeCount + 1 = fuel
  tnlen : TN.length = tys.length
  ttlen : TT.length = tys.length
  lslen : LS.length = tys.length
  ordlen : ordered.length = cts.length
  order : ∀ i (hi : i < LS.length) c (hc : c < LS[i].length),
    ∃ k, ∃ _ : fpos LS i + c < ordered.length, ordered[fpos LS i + c] = (cts[k]!, TN[i]!) ∧
      CtorOK st a cts CN LS[i][c] c (TN[i]!) nPd fuel k
  recs : ∀ r ∈ (if (tys.any fun x => x.numNested != 0) = true then [] else rcs),
    RecOK st a TN TT nPd tys.length ordered.length fuel r
  /-- the fuel is a word (it bounds the telescopes, so the twin's `addWord`s stay below a word) -/
  fuelW : fuel < 2 ^ 64

/-- `indPiTeleLen` counts fewer binders than its fuel. -/
theorem indPiTeleLen_lt : ∀ (fuel : Nat) (h : EIdx) (a a' : AState) (n : Nat),
    (ConRon.Arena.Frontend.indPiTeleLen fuel h).run a = .ok (n, a') → n < fuel
  | 0, _, _, _, _, e => by cases e
  | fuel + 1, h, a, a', n, e => by
    unfold ConRon.Arena.Frontend.indPiTeleLen at e
    simp only [StateT.run_bind] at e
    rcases hv : (view h).run a with _ | ⟨v, a1⟩ <;> rw [hv] at e
    · cases e
    · cases v
      case forallE =>
        dsimp only [bind, Except.bind, StateT.bind, StateT.run] at e
        rcases hr : ConRon.Arena.Frontend.indPiTeleLen fuel _ a1 with _ | ⟨k, a2⟩ <;> rw [hr] at e
        · cases e
        · cases e
          exact Nat.succ_lt_succ (indPiTeleLen_lt fuel _ a1 a2 k hr)
      all_goals (cases e; omega)

/-- `piSortTeleLen?` counts fewer binders than its fuel. -/
theorem piSortTeleLen?_lt : ∀ (fuel : Nat) (h : EIdx) (a a' : AState) (k : Nat),
    (piSortTeleLen? fuel h).run a = .ok (some k, a') → k < fuel
  | 0, _, _, _, _, e => by cases e
  | fuel + 1, h, a, a', n, e => by
    unfold piSortTeleLen? at e
    simp only [StateT.run_bind] at e
    rcases hv : (view h).run a with _ | ⟨v, a1⟩ <;> rw [hv] at e
    · cases e
    · cases v
      case forallE =>
        dsimp only [bind, Except.bind, StateT.bind, StateT.run] at e
        rcases hr : piSortTeleLen? fuel _ a1 with _ | ⟨_ | k, a2⟩ <;> rw [hr] at e
        · cases e
        · cases e
        · cases e
          exact Nat.succ_lt_succ (piSortTeleLen?_lt fuel _ a1 a2 k hr)
      case sort => cases e; omega
      all_goals cases e

theorem storeFuel_run (a : AState) :
    (ConRon.Arena.Frontend.storeFuel).run a = .ok (a.store.nodeCount + 1, a) := by rfl

/-- A read-only `forIn` that yields at every element, from any initial state equal to `S 0`. -/
theorem forIn_yield' {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) (xs : List α)
    (init : β) (S : Nat → β) (h0 : S 0 = init)
    (h : ∀ i (hi : i < xs.length), (f xs[i] (S i)).run a = .ok (.yield (S (i + 1)), a)) :
    (forIn xs init f).run a = .ok (S xs.length, a) := by
  subst h0; exact forIn_yield f a xs S h

/-- **The block's `all` lists agree**: every type and recursor record lists the block's type
names, so `allMismatchD` finds no mismatch. -/
theorem allMismatchD_none {st : StateD} {a : AState} {TN : List NIdx} {tys : List IndTypeRec}
    {rcs : List IndRecRec} (hT : ∀ t ∈ tys, (t.all.mapM st.name).run a = .ok (TN, a))
    (hR : ∀ r ∈ rcs, (r.all.mapM st.name).run a = .ok (TN, a)) :
    (ConRon.Arena.Frontend.allMismatchD st TN tys rcs).run a = .ok (none, a) := by
  unfold ConRon.Arena.Frontend.allMismatchD
  rw [run_bind _ _ a _ (forIn_yield' _ a _ _ (fun _ => ((none : Option (Option String)), ())) rfl ?h1)]
  case h1 =>
    intro i hi
    rw [run_bind _ _ a _ (hT _ (List.getElem_mem hi))]
    simp only [beq_self_eq_true, ite_true]
    rfl
  simp only []
  rw [run_bind _ _ a _ (forIn_yield' _ a _ _ (fun _ => ((none : Option (Option String)), ())) rfl ?h2)]
  case h2 =>
    intro i hi
    rw [run_bind _ _ a _ (hR _ (List.getElem_mem hi))]
    simp only [beq_self_eq_true, ite_true]
    rfl
  rfl

theorem fpos_succ (LS : List (List NIdx)) (i : Nat) (hi : i < LS.length) :
    fpos LS (i + 1) = fpos LS i + LS[i].length := by
  unfold fpos
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem fpos_full (LS : List (List NIdx)) : fpos LS LS.length = LS.flatten.length := by
  rw [fpos, List.take_length]
  induction LS with
  | nil => rfl
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append]
    rw [ih]

theorem fpos_lt (LS : List (List NIdx)) (i c : Nat) (hi : i < LS.length) (hc : c < LS[i].length) :
    fpos LS i + c < LS.flatten.length := by
  induction LS generalizing i with
  | nil => simp at hi
  | cons l L ih =>
    cases i with
    | zero => simp [fpos] at hc ⊢; omega
    | succ i =>
      have := ih i (by simpa using hi) (by simpa using hc)
      simp only [fpos, List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons,
        List.length_append] at this ⊢
      omega

theorem getElem_flatten' (LS : List (List NIdx)) (i c : Nat) (hi : i < LS.length) (hc : c < LS[i].length) :
    LS[i][c] = LS.flatten[fpos LS i + c]'(fpos_lt LS i c hi hc) := by
  induction LS generalizing i with
  | nil => simp at hi
  | cons l L ih =>
    cases i with
    | zero => simp [fpos, List.getElem_append_left (show c < l.length by simpa using hc)]
    | succ i =>
      have h1 := ih i (by simpa using hi) (by simpa using hc)
      simp only [List.getElem_cons_succ] at h1 ⊢
      rw [h1]
      simp only [List.flatten_cons]
      rw [List.getElem_append_right (by simp only [fpos, List.take_succ_cons, List.map_cons, List.sum_cons]; omega)]
      congr 1
      simp only [fpos, List.take_succ_cons, List.map_cons, List.sum_cons]; omega

theorem flat_pos (LS : List (List NIdx)) (p : Nat) (hp : p < LS.flatten.length) :
    ∃ i c, ∃ (hi : i < LS.length), c < LS[i].length ∧ fpos LS i + c = p := by
  induction LS generalizing p with
  | nil => simp at hp
  | cons l L ih =>
    by_cases hpl : p < l.length
    · exact ⟨0, p, by simp, by simpa using hpl, by simp [fpos]⟩
    · obtain ⟨i, c, hi, hc, he⟩ := ih (p - l.length) (by rw [List.flatten_cons, List.length_append] at hp; omega)
      refine ⟨i + 1, c, by simpa using hi, by simpa using hc, ?_⟩
      simp only [fpos, List.take_succ_cons, List.map_cons, List.sum_cons] at he ⊢
      omega

theorem take_push {α : Type} (l : List α) (p : Nat) (hp : p < l.length) :
    (l.take p).toArray.push l[p] = (l.take (p + 1)).toArray := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp]; simp

set_option hygiene false in
/-- The recursor loop of `validateIndD`. -/
macro "recs_tac" : tactic => `(tactic| (
  rw [run_bind _ _ a _ (forIn_yield' _ a _ _
    (fun _ => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)), ())) rfl ?rstep)]
  case rstep =>
    intro j hj
    obtain ⟨rn, hrn, h1, h2, h3, v, hv, hin⟩ := hV.recs _ (List.getElem_mem hj)
    rw [run_bind _ _ a _ hrn]
    simp only [h1, h2, h3, beq_self_eq_true, ite_true]
    all_goals
      rw [run_bind _ _ a _ hv]
      rcases v with _ | ⟨T, sv⟩ | ⟨T, nv⟩
      · rfl
      · by_cases hsv : sv = "rec"
        · subst hsv
          simp only []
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
  rfl))

theorem validateIndD_ok {st : StateD} {a : AState} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} {TN : List NIdx} {TT : List EIdx} {LS : List (List NIdx)} {CN : List NIdx}
    {fuel nPd : Nat} {ordered : List (IndCtorRec × NIdx)}
    (hV : VFacts st a tys cts rcs TN TT LS CN fuel nPd ordered) :
    (ConRon.Arena.Frontend.validateIndD st tys cts rcs).run a = .ok (.inr (ordered, nPd), a) := by
  unfold ConRon.Arena.Frontend.validateIndD
  simp only [hV.safe, hV.flags, Bool.false_eq_true, ite_false]
  rw [← hV.np1, ite_eq_left hV.np2]
  rw [run_bind _ _ a _ hV.tn, run_bind _ _ a _ (allMismatchD_none hV.allT hV.allR)]
  rw [run_bind _ _ a _ hV.tt, run_bind _ _ a _ hV.ls, run_bind _ _ a _ hV.cn]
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
  recs_tac

end L.Front.Ind
