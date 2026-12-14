module

public import ConAgua.Front.IndValidTwin
public import Std.Tactic.BVDecide.Normalize.BitVec
public import Std.Tactic.BVDecide.Normalize.Prop
public import ConAgua.Arena.GrindAttr
public import ConAgua.L.GrindAttr
public import ConRon.Bridge.Frontend.Lines
import ConAgua.Front.IndApplyRefine
import ConAgua.Arena.AddWord

@[expose] public section

/-!
# The early checks and the constructor order of `validateIndD`, twin side

`validateIndD` stops with a record verdict at an early check (`validateIndD_np`,
`validateIndD_nodup`, `validateIndD_len`) or inside the constructor-order loop
(`validateIndD_orderFail`, from `OrderFail`). `OrderFailW` is where `vi_order` stops, on the L
memory (`order_ref`'s error half, `IndApplyRefine8.lean`); `orderFail_of_W` turns it into the
twin's `OrderFail`.
-/

open L.Arena
open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec)

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Front.Ind

/-! ## The twin side -/

/-- A `forIn` whose body yields at the elements before `i` and is done at element `i`. -/
theorem forIn_done {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) :
    ∀ (xs : List α) (S : Nat → β) (i : Nat) (hi : i < xs.length) (b : β),
    (∀ j (hj : j < i), (f (xs[j]'(by omega)) (S j)).run a = .ok (.yield (S (j + 1)), a)) →
    (f xs[i] (S i)).run a = .ok (.done b, a) →
    (forIn xs (S 0) f).run a = .ok (b, a) := by
  intro xs
  induction xs with
  | nil => intro S i hi; simp at hi
  | cons x xs ih =>
    intro S i hi b hy hd
    rw [List.forIn_cons]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hd
      rw [run_bind _ _ a _ hd]; rfl
    | succ i =>
      have h0 := hy 0 (by omega)
      simp only [List.getElem_cons_zero] at h0
      rw [run_bind _ _ a _ h0]
      exact ih (fun j => S (j + 1)) i (by simp at hi; omega) b
        (fun j hj => by have := hy (j + 1) (by omega); simpa using this) (by simpa using hd)


/-! ### A twin computation that stops: a value, or a reject in the monad -/

/-- From `a`, `x` returns a value satisfying `P` and keeps the state, or fails in the monad with a
reject (class `1`: an index read that misses). -/
def StopsV {β : Type} (x : AM β) (a : AState) (P : β → Prop) : Prop :=
  (∃ z, P z ∧ x.run a = .ok (z, a)) ∨ ∃ ce, x.run a = .error ce ∧ twinCls ce = 1

theorem StopsV.bind_ok {α β : Type} {x : AM α} {k : α → AM β} {a : AState} {y : α} {R : β → Prop}
    (hx : x.run a = .ok (y, a)) (hk : StopsV (k y) a R) : StopsV (x >>= k) a R := by
  unfold StopsV at *; rw [run_bind _ _ a _ hx]; exact hk

theorem StopsV.bind_err {α β : Type} {x : AM α} {k : α → AM β} {a : AState} {ce : CheckError}
    {R : β → Prop} (hx : x.run a = .error ce) (hc : twinCls ce = 1) : StopsV (x >>= k) a R :=
  .inr ⟨ce, by simp only [StateT.run_bind, hx]; rfl, hc⟩

theorem StopsV.bind {α β : Type} {x : AM α} {k : α → AM β} {a : AState} {P : α → Prop}
    {R : β → Prop} (hx : StopsV x a P) (hk : ∀ y, P y → StopsV (k y) a R) : StopsV (x >>= k) a R := by
  rcases hx with ⟨y, hy, hr⟩ | ⟨ce, hr, hc⟩
  · exact StopsV.bind_ok hr (hk y hy)
  · exact StopsV.bind_err hr hc

theorem StopsV.mono {β : Type} {x : AM β} {a : AState} {P R : β → Prop} (h : StopsV x a P)
    (hPR : ∀ z, P z → R z) : StopsV x a R := by
  rcases h with ⟨z, hz, hr⟩ | h
  · exact .inl ⟨z, hPR z hz, hr⟩
  · exact .inr h

/-- A `forIn` whose body yields at the elements before `i` and stops at element `i` (`done`, or a
reject). -/
theorem StopsV.loop {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) :
    ∀ (xs : List α) (S : Nat → β) (i : Nat) (hi : i < xs.length) (P : β → Prop),
    (∀ j (hj : j < i), (f (xs[j]'(by omega)) (S j)).run a = .ok (.yield (S (j + 1)), a)) →
    StopsV (f xs[i] (S i)) a (fun s => ∃ b, s = .done b ∧ P b) →
    StopsV (ForIn.forIn xs (S 0) f) a P := by
  intro xs
  induction xs with
  | nil => intro S i hi; simp at hi
  | cons x xs ih =>
    intro S i hi P hy hd
    rw [List.forIn_cons]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hd
      refine StopsV.bind hd ?_
      rintro _ ⟨b, rfl, hb⟩
      exact .inl ⟨b, hb, rfl⟩
    | succ i =>
      have h0 := hy 0 (by omega)
      simp only [List.getElem_cons_zero] at h0
      refine StopsV.bind_ok h0 ?_
      exact ih (fun j => S (j + 1)) i (by simp at hi; omega) P
        (fun j hj => by have := hy (j + 1) (by omega); simpa using this) (by simpa using hd)

theorem StopsV.loop' {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) (xs : List α)
    (init : β) (S : Nat → β) (h0 : S 0 = init) (i : Nat) (hi : i < xs.length) (P : β → Prop)
    (hy : ∀ j (hj : j < i), (f (xs[j]'(by omega)) (S j)).run a = .ok (.yield (S (j + 1)), a))
    (hd : StopsV (f xs[i] (S i)) a (fun s => ∃ b, s = .done b ∧ P b)) :
    StopsV (ForIn.forIn xs init f) a P := by
  subst h0; exact StopsV.loop f a xs S i hi P hy hd

/-- A stopping validation is the record's verdict claim: an `.invalid` verdict or a reject in the
monad, both of class `1`. -/
theorem claimL_of_stops {β : Type} {T : AM (RecordVerdict ⊕ β)} {a : AState} {e : Err}
    (h : StopsV T a (fun z => ∃ w, z = .inl (.invalid w))) (hk : e.cls = 1) :
    (∃ ce, T.run a = .error ce ∧ twinCls ce = e.cls) ∨
      ∃ v a', T.run a = .ok (.inl v, a') ∧ twinCls v.toError = e.cls := by
  rcases h with ⟨z, ⟨w, rfl⟩, hr⟩ | ⟨ce, hr, hc⟩
  · exact .inr ⟨_, a, hr, by rw [hk]; rfl⟩
  · exact .inl ⟨ce, hr, by rw [hk, hc]⟩

/-- The names the validation reads back for its messages are bound handles: every handle of the
parse state's name table reads back. -/
def NamesRead (st : StateD) (a : AState) : Prop :=
  ∀ i h, st.names.get? i = some h → ∃ x, (readName h).run a = .ok (x, a)

theorem name_run {st : StateD} {a a' : AState} {i : Nat} {h : NIdx}
    (hr : (st.name i).run a = .ok (h, a')) : st.names.get? i = some h ∧ a' = a := by
  unfold StateD.name at hr
  cases hg : st.names.get? i with
  | none => rw [hg] at hr; cases hr
  | some h' => rw [hg] at hr; cases hr; exact ⟨rfl, rfl⟩

/-- The values of a `mapM` of a read-only step whose values satisfy `P` satisfy `P`; the state
is unchanged. -/
theorem mapM_all {α β : Type} (P : β → Prop) (f : α → AM β)
    (hf : ∀ x a v a', (f x).run a = .ok (v, a') → P v ∧ a' = a) :
    ∀ (xs : List α) (a a' : AState) (ys : List β), (xs.mapM f).run a = .ok (ys, a') →
      (∀ y ∈ ys, P y) ∧ a' = a := by
  intro xs
  induction xs with
  | nil => intro a a' ys h; simp only [List.mapM_nil] at h; cases h; simp
  | cons x xs ih =>
    intro a a' ys h
    simp only [List.mapM_cons, StateT.run_bind] at h
    cases h1 : (f x).run a with
    | error e => rw [h1] at h; cases h
    | ok q =>
      obtain ⟨v, a1⟩ := q
      rw [h1] at h
      obtain ⟨hv, ha⟩ := hf x a v a1 h1
      simp only [except_ok_bind] at h
      cases h2 : (xs.mapM f).run a1 with
      | error e => rw [h2] at h; cases h
      | ok q2 =>
        obtain ⟨vs, a2⟩ := q2
        rw [h2] at h
        simp only [except_ok_bind] at h
        cases h
        obtain ⟨h3, h4⟩ := ih a1 _ vs h2
        refine ⟨fun y hy => ?_, h4.trans ha⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hv
        · exact h3 y hy

theorem name_all (st : StateD) : ∀ x a v a', (st.name x).run a = .ok (v, a') →
    (∃ i, st.names.get? i = some v) ∧ a' = a :=
  fun x _ _ _ h => ⟨⟨x, (name_run h).1⟩, (name_run h).2⟩

/-- A `bind` whose first step ends in `a` with a value satisfying `P`, the rest from any such value
ending in `a` with a value satisfying `R`. -/
theorem run_bind_ex {α γ : Type} {x : AM α} {k : α → AM γ} {a : AState} (P : α → Prop)
    {R : γ → Prop} (hx : ∃ y, P y ∧ x.run a = .ok (y, a))
    (hk : ∀ y, P y → ∃ z, R z ∧ (k y).run a = .ok (z, a)) :
    ∃ z, R z ∧ (x >>= k).run a = .ok (z, a) := by
  obtain ⟨y, hy, hxr⟩ := hx
  obtain ⟨z, hz, hkr⟩ := hk y hy
  exact ⟨z, hz, by rw [run_bind _ _ a _ hxr]; exact hkr⟩

/-- `forIn_done'` with the final value known only by a property. -/
theorem forIn_done_ex {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) (xs : List α)
    (init : β) (S : Nat → β) (h0 : S 0 = init) (i : Nat) (hi : i < xs.length) (P : β → Prop)
    (hy : ∀ j (hj : j < i), (f (xs[j]'(by omega)) (S j)).run a = .ok (.yield (S (j + 1)), a))
    (hd : ∃ b, P b ∧ (f xs[i] (S i)).run a = .ok (.done b, a)) :
    ∃ b, P b ∧ (forIn xs init f).run a = .ok (b, a) := by
  obtain ⟨b, hb, hdr⟩ := hd
  exact ⟨b, hb, by subst h0; exact forIn_done f a xs S i hi b hy hdr⟩

/-- **The validation's facts before its constructor order**: the lookups ran (read-only). -/
structure VPre (st : StateD) (a : AState) (tys : List IndTypeRec) (cts : List IndCtorRec)
    (rcs : List IndRecRec) (TN : List NIdx) (TT : List EIdx) (LS : List (List NIdx)) (CN : List NIdx) (nPd : Nat) : Prop where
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


theorem twinCls_declined (w : String) : twinCls (RecordVerdict.declined w).toError = 2 := by
  simp [RecordVerdict.toError, twinCls]

theorem twinCls_invalid (w : String) : twinCls (RecordVerdict.invalid w).toError = 1 := by
  simp [RecordVerdict.toError, twinCls]

/-- **The block's type records disagree on `numParams`**: declined. -/
theorem validateIndD_np {st : StateD} {a : AState} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} (hsafe : (tys.any fun x => x.isUnsafe) = false)
    (hfl : blockFlagsErrD tys = none)
    (hnp : ((tys.map fun x => x.numParams).all fun x =>
      x == (tys.map fun x => x.numParams).head?.getD 0) = false) :
    ∃ v, (ConRon.Arena.Frontend.validateIndD st tys cts rcs).run a = .ok (.inl v, a) ∧
      twinCls v.toError = 2 := by
  refine ⟨_, ?_, twinCls_declined "inductive block whose type records disagree on numParams"⟩
  unfold ConRon.Arena.Frontend.validateIndD
  simp only [hsafe, hfl, Bool.false_eq_true, ite_false, hnp]
  rfl


/-- **A constructor name listed twice**: invalid. -/
theorem validateIndD_nodup {st : StateD} {a : AState} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} {TN : List NIdx} {TT : List EIdx} {LS : List (List NIdx)} {CN : List NIdx}
    {nPd : Nat} (hV : VPre st a tys cts rcs TN TT LS CN nPd) (hnd : ¬ LS.flatten.Nodup) :
    ∃ v, (ConRon.Arena.Frontend.validateIndD st tys cts rcs).run a = .ok (.inl v, a) ∧
      twinCls v.toError = 1 := by
  refine ⟨_, ?_, twinCls_invalid "duplicate constructor name in an inductive type's ctors"⟩
  unfold ConRon.Arena.Frontend.validateIndD
  simp only [hV.safe, hV.flags, Bool.false_eq_true, ite_false]
  rw [← hV.np1, ite_eq_left hV.np2]
  rw [run_bind _ _ a _ hV.tn, run_bind _ _ a _ (allMismatchD_none hV.allT hV.allR),
    run_bind _ _ a _ hV.tt, run_bind _ _ a _ hV.ls, run_bind _ _ a _ hV.cn]
  rw [ite_eq_right hnd]
  rfl

/-- **The listed constructors are not the constructor records**: invalid. -/
theorem validateIndD_len {st : StateD} {a : AState} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} {TN : List NIdx} {TT : List EIdx} {LS : List (List NIdx)} {CN : List NIdx}
    {nPd : Nat} (hV : VPre st a tys cts rcs TN TT LS CN nPd) (hnd : LS.flatten.Nodup)
    (hlen : LS.flatten.length ≠ cts.length) :
    ∃ v, (ConRon.Arena.Frontend.validateIndD st tys cts rcs).run a = .ok (.inl v, a) ∧
      twinCls v.toError = 1 := by
  refine ⟨_, ?_, twinCls_invalid (s!"the inductive block lists {LS.flatten.length} constructors \
      and carries {cts.length} constructor records")⟩
  unfold ConRon.Arena.Frontend.validateIndD
  simp only [hV.safe, hV.flags, Bool.false_eq_true, ite_false]
  rw [← hV.np1, ite_eq_left hV.np2]
  rw [run_bind _ _ a _ hV.tn, run_bind _ _ a _ (allMismatchD_none hV.allT hV.allR),
    run_bind _ _ a _ hV.tt, run_bind _ _ a _ hV.ls, run_bind _ _ a _ hV.cn]
  rw [ite_eq_left hnd]
  simp only [beq_iff_eq, hlen, ite_false]
  rfl


/-- **The twin's `allMismatchD` stops**: at type record `i` (the earlier ones agreeing), or, every
type record agreeing, at recursor record `i` (the earlier ones agreeing). -/
def AllFail (st : StateD) (a : AState) (TN : List NIdx) (tys : List IndTypeRec)
    (rcs : List IndRecRec) : Prop :=
  (∃ i, ∃ hi : i < tys.length,
    (∀ j (hj : j < i), ((tys[j]'(by omega)).all.mapM st.name).run a = .ok (TN, a)) ∧
    AllStop st a TN tys[i].all tys[i].cv.name) ∨
  ((∀ t ∈ tys, (t.all.mapM st.name).run a = .ok (TN, a)) ∧
    ∃ i, ∃ hi : i < rcs.length,
      (∀ j (hj : j < i), ((rcs[j]'(by omega)).all.mapM st.name).run a = .ok (TN, a)) ∧
      AllStop st a TN rcs[i].all rcs[i].cv.name)

theorem readNames_ok (a : AState) : ∀ l : List NIdx, (∀ y ∈ l, ∃ x, (readName y).run a = .ok (x, a)) →
    ∃ xs, (readNames l).run a = .ok (xs, a)
  | [], _ => ⟨[], rfl⟩
  | y :: l, h => by
    obtain ⟨x, hx⟩ := h y (by simp)
    obtain ⟨xs, hxs⟩ := readNames_ok a l (fun z hz => h z (by simp [hz]))
    refine ⟨x :: xs, ?_⟩
    simp only [readNames]
    rw [run_bind _ _ a _ hx, run_bind _ _ a _ hxs]
    rfl

/-- The handles a `mapM` of name lookups returns read back. -/
theorem names_read {st : StateD} {a : AState} (hRN : NamesRead st a) {l : List Nat} {hs : List NIdx}
    (h : (l.mapM st.name).run a = .ok (hs, a)) : ∀ y ∈ hs, ∃ x, (readName y).run a = .ok (x, a) :=
  fun y hy => by
    obtain ⟨j, hj⟩ := (mapM_all _ st.name (name_all st) l a a hs h).1 y hy
    exact hRN j y hj

/-- **`allMismatchD` stops**: it finds a mismatch, or one of its reads misses. -/
theorem allMismatchD_stops {st : StateD} {a : AState} {TN : List NIdx} {tys : List IndTypeRec}
    {rcs : List IndRecRec} (hF : AllFail st a TN tys rcs) (hRN : NamesRead st a)
    (hTN : ∀ y ∈ TN, ∃ x, (readName y).run a = .ok (x, a)) :
    StopsV (ConRon.Arena.Frontend.allMismatchD st TN tys rcs) a (fun z => ∃ e, z = some e) := by
  obtain ⟨xT, hxT⟩ := readNames_ok a TN hTN
  -- one record's stopping step
  have hbad : ∀ {α : Type} (x : α) (al : α → List Nat) (nm : α → Nat) (pre : String),
      AllStop st a TN (al x) (nm x) →
        StopsV (do
          let an ← (al x).mapM st.name
          if (an == TN) = true then pure (ForInStep.yield ((none : Option (Option String)), ()))
          else do
            let n1 ← st.name (nm x)
            let n2 ← readName n1
            let n3 ← readNames an
            let n4 ← readNames TN
            pure (ForInStep.done (some (some (toString pre ++ toString n2 ++ toString " lists " ++
              toString n3 ++ toString " in its all field; the block's types are " ++
              toString n4)), ())) : AM (ForInStep (Option (Option String) × Unit))) a
          (fun s => ∃ b, s = .done b ∧ ∃ e, b = (some (some e), ())) := by
    intro α x al nm pre hS
    rcases hS with ⟨an, h1, hne, h, hh⟩ | ⟨ce, h1, hc⟩ | ⟨an, h1, hne, ce, hh, hc⟩
    · obtain ⟨x2, hx2⟩ := hRN _ h (name_run hh).1
      obtain ⟨x3, hx3⟩ := readNames_ok a an (names_read hRN h1)
      refine StopsV.bind_ok h1 ?_
      simp only [beq_iff_eq, hne, ite_false]
      unfold StopsV
      rw [run_bind _ _ a _ hh, run_bind _ _ a _ hx2, run_bind _ _ a _ hx3, run_bind _ _ a _ hxT]
      exact .inl ⟨_, ⟨_, rfl, _, rfl⟩, rfl⟩
    · exact StopsV.bind_err h1 hc
    · refine StopsV.bind_ok h1 ?_
      simp only [beq_iff_eq, hne, ite_false]
      exact StopsV.bind_err hh hc
  unfold ConRon.Arena.Frontend.allMismatchD
  rcases hF with ⟨i, hi, hpre, hb⟩ | ⟨hT, i, hi, hpre, hb⟩
  · refine StopsV.bind (P := fun b => ∃ e, b = ((some (some e) : Option (Option String)), ())) ?_ ?_
    · exact StopsV.loop' _ a tys _ (fun _ => ((none : Option (Option String)), ())) rfl i hi _
        (fun j hj => by
          rw [run_bind _ _ a _ (hpre j hj)]
          simp only [beq_self_eq_true, ite_true]
          rfl)
        (hbad tys[i] IndTypeRec.all (fun t => t.cv.name) "inductive type " hb)
    · rintro _ ⟨e, rfl⟩; exact .inl ⟨_, ⟨e, rfl⟩, rfl⟩
  · refine StopsV.bind_ok (forIn_yield' _ a _ _ (fun _ => ((none : Option (Option String)), ())) rfl ?h1) ?_
    case h1 =>
      intro j hj
      rw [run_bind _ _ a _ (hT _ (List.getElem_mem hj))]
      simp only [beq_self_eq_true, ite_true]
      rfl
    simp only []
    refine StopsV.bind (P := fun b => ∃ e, b = ((some (some e) : Option (Option String)), ())) ?_ ?_
    · exact StopsV.loop' _ a rcs _ (fun _ => ((none : Option (Option String)), ())) rfl i hi _
        (fun j hj => by
          rw [run_bind _ _ a _ (hpre j hj)]
          simp only [beq_self_eq_true, ite_true]
          rfl)
        (hbad rcs[i] IndRecRec.all (fun r => r.cv.name) "recursor " hb)
    · rintro _ ⟨e, rfl⟩; exact .inl ⟨_, ⟨e, rfl⟩, rfl⟩

/-- **A record's `all` list is not the block's type names, or does not read**: invalid. -/
theorem validateIndD_all {st : StateD} {a : AState} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} {TN : List NIdx} {nPd : Nat} (hsafe : (tys.any fun x => x.isUnsafe) = false)
    (hfl : blockFlagsErrD tys = none) (np1 : nPd = (tys.map fun x => x.numParams).head?.getD 0)
    (np2 : ((tys.map fun x => x.numParams).all fun x => x == nPd) = true)
    (htn : (tys.mapM fun t : IndTypeRec => st.name t.cv.name).run a = .ok (TN, a))
    (hF : AllFail st a TN tys rcs) (hRN : NamesRead st a) :
    StopsV (ConRon.Arena.Frontend.validateIndD st tys cts rcs) a
      (fun z => ∃ w, z = .inl (.invalid w)) := by
  have he := allMismatchD_stops hF hRN (fun y hy => by
    obtain ⟨j, hj⟩ := (mapM_all _ (fun t : IndTypeRec => st.name t.cv.name)
      (fun t => name_all st t.cv.name) _ a a TN htn).1 y hy
    exact hRN j y hj)
  unfold ConRon.Arena.Frontend.validateIndD
  simp only [hsafe, hfl, Bool.false_eq_true, ite_false]
  rw [← np1, ite_eq_left np2]
  refine StopsV.bind_ok htn (StopsV.bind he ?_)
  rintro _ ⟨e, rfl⟩
  exact .inl ⟨_, ⟨e, rfl⟩, rfl⟩

theorem forIn_done' {α β : Type} (f : α → β → AM (ForInStep β)) (a : AState) (xs : List α)
    (init : β) (S : Nat → β) (h0 : S 0 = init) (i : Nat) (hi : i < xs.length) (b : β)
    (hy : ∀ j (hj : j < i), (f (xs[j]'(by omega)) (S j)).run a = .ok (.yield (S (j + 1)), a))
    (hd : (f xs[i] (S i)).run a = .ok (.done b, a)) :
    (forIn xs init f).run a = .ok (b, a) := by
  subst h0; exact forIn_done f a xs S i hi b hy hd

/-- **The twin's constructor order stops at type `i`, position `c`**: every constructor before
passes its checks (`CtorOK`), constructor `c` of type `i` fails them (`CtorFail`). -/
def OrderFail (st : StateD) (a : AState) (cts : List IndCtorRec) (CN TN : List NIdx)
    (LS : List (List NIdx)) (np fuel : Nat) : Prop :=
  ∃ i, ∃ hi : i < LS.length, ∃ c, ∃ hc : c < LS[i].length,
    (∀ i' (hi' : i' < LS.length), i' < i → ∀ c' (hc' : c' < LS[i'].length),
      ∃ k, CtorOK st a cts CN LS[i'][c'] c' (TN[i']!) np fuel k) ∧
    (∀ c' (hc' : c' < c), ∃ k, CtorOK st a cts CN (LS[i][c']'(by omega)) c' (TN[i]!) np fuel k) ∧
    CtorFail st a cts CN LS[i][c] c (TN[i]!) np fuel

theorem run_bind_err' {α γ : Type} {x : AM α} {a : AState} {ce : CheckError}
    (h : x.run a = .error ce) (k : α → AM γ) : (x >>= k).run a = .error ce := by
  simp only [StateT.run_bind, h]; rfl

theorem run_bind_exG {α γ δ : Type} {x : AM α} {k : α → AM γ} {a : AState} (g : δ → γ) (P : α → Prop)
    {R : δ → Prop} (hx : ∃ y, P y ∧ x.run a = .ok (y, a))
    (hk : ∀ y, P y → ∃ z, R z ∧ (k y).run a = .ok (g z, a)) :
    ∃ z, R z ∧ (x >>= k).run a = .ok (g z, a) := by
  obtain ⟨y, hy, hxr⟩ := hx
  obtain ⟨z, hz, hkr⟩ := hk y hy
  exact ⟨z, hz, by rw [run_bind _ _ a _ hxr]; exact hkr⟩

/-- **The constructor order stops**: the twin's validation returns an `.invalid` verdict. -/
theorem validateIndD_orderFail {st : StateD} {a : AState} {tys : List IndTypeRec}
    {cts : List IndCtorRec} {rcs : List IndRecRec} {TN : List NIdx} {TT : List EIdx}
    {LS : List (List NIdx)} {CN : List NIdx} {nPd fuel : Nat} (hV : VPre st a tys cts rcs TN TT LS CN nPd)
    (hnd : LS.flatten.Nodup) (hlen : LS.flatten.length = cts.length) (hzl : TN.length = LS.length)
    (hRN : NamesRead st a) (hfuel : a.store.nodeCount + 1 = fuel)
    (hcW : ∀ c ∈ cts, nPd + c.numFields < 2 ^ 64)
    (hO : OrderFail st a cts CN TN LS nPd fuel) :
    StopsV (ConRon.Arena.Frontend.validateIndD st tys cts rcs) a
      (fun z => ∃ w, z = Sum.inl (RecordVerdict.invalid w)) := by
  obtain ⟨i, hi, c, hc, hpre, hpre', hfail⟩ := hO
  subst hfuel
  -- the handles the messages read back
  have hTNr : ∀ y ∈ TN, ∃ x, (readName y).run a = .ok (x, a) := fun y hy => by
    obtain ⟨j, hj⟩ := (mapM_all _ (fun t : IndTypeRec => st.name t.cv.name) (fun t => name_all st t.cv.name) _ a a TN hV.tn).1 y hy
    exact hRN j y hj
  have hLSr : ∀ l ∈ LS, ∀ y ∈ l, ∃ x, (readName y).run a = .ok (x, a) := fun l hl y hy => by
    have := (mapM_all (fun l : List NIdx => ∀ y ∈ l, ∃ j, st.names.get? j = some y) _
      (fun t a v a' h => mapM_all _ _ (name_all st) t.ctors a a' v h) _ a a LS hV.ls).1 l hl y hy
    obtain ⟨j, hj⟩ := this
    exact hRN j y hj
  unfold ConRon.Arena.Frontend.validateIndD
  simp only [hV.safe, hV.flags, Bool.false_eq_true, ite_false]
  rw [← hV.np1, ite_eq_left hV.np2]
  unfold StopsV
  rw [run_bind _ _ a _ hV.tn, run_bind _ _ a _ (allMismatchD_none hV.allT hV.allR),
    run_bind _ _ a _ hV.tt, run_bind _ _ a _ hV.ls, run_bind _ _ a _ hV.cn]
  rw [ite_eq_left hnd]
  simp only [hlen, beq_self_eq_true, ite_true]
  rw [run_bind _ _ a _ (storeFuel_run a)]
  show StopsV _ a _
  let TS : List (List NIdx) := (List.range LS.length).map fun j => (LS[j]!).map fun _ => TN[j]!
  have hTSl : TS.map List.length = LS.map List.length := by
    apply List.ext_getElem (by simp [TS])
    intro j h1 h2
    simp only [TS, List.getElem_map, List.getElem_range, List.length_map]
    rw [getElem!_pos LS j (by simpa using h2)]
  have hTSf : TS.flatten.length = LS.flatten.length := by
    rw [List.length_flatten, List.length_flatten, hTSl]
  let ordered : List (IndCtorRec × NIdx) :=
    (LS.flatten.zip TS.flatten).map fun x => (cts[((ctorIxOf CN)[x.1]?).getD 0]!, x.2)
  have hordl : ordered.length = LS.flatten.length := by
    simp only [ordered, List.length_map, List.length_zip, hTSf, Nat.min_self]
  have hord : ∀ i' (hi' : i' < LS.length) c' (hc' : c' < LS[i'].length) k,
      (ctorIxOf CN)[LS[i'][c']]? = some k →
      ∃ hp : fpos LS i' + c' < ordered.length, ordered[fpos LS i' + c'] = (cts[k]!, TN[i']!) := by
    intro i' hi' c' hc' k hk
    have hp := fpos_lt LS i' c' hi' hc'
    have hiT : i' < TS.length := by simp [TS, hi']
    have hcT : c' < TS[i'].length := by
      simp only [TS, List.getElem_map, List.getElem_range, List.length_map]
      rw [getElem!_pos LS i' hi']; exact hc'
    have hfT : fpos TS i' = fpos LS i' := by
      rw [fpos, fpos, List.map_take, List.map_take, hTSl]
    have eT := getElem_flatten' TS i' c' hiT hcT
    have eL := getElem_flatten' LS i' c' hi' hc'
    refine ⟨by rw [hordl]; exact hp, ?_⟩
    simp only [ordered, List.getElem_map, List.getElem_zip]
    rw [← eL, hk]
    have : TS.flatten[fpos LS i' + c']'(by rw [hTSf]; exact hp) = TN[i']! := by
      have e2 : TS.flatten[fpos LS i' + c']'(by rw [hTSf]; exact hp) =
          TS.flatten[fpos TS i' + c']'(fpos_lt TS i' c' hiT hcT) := by simp only [hfT]
      rw [e2, ← eT]
      simp [TS]
    rw [this]; rfl
  refine StopsV.bind (P := fun b => ∃ w, b.1 = some (Sum.inl (RecordVerdict.invalid w))) ?_ ?_
  rotate_left
  · rintro ⟨r, arr⟩ ⟨w, hw⟩
    simp only at hw; subst hw
    exact .inl ⟨_, ⟨w, rfl⟩, rfl⟩
  have hzl' : (TN.zip LS).length = LS.length := by simp [hzl]
  refine StopsV.loop' _ a _ _ (fun i => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)),
    (ordered.take (fpos LS i)).toArray)) (by simp [fpos]) i (by rw [hzl']; exact hi) _ ?_ ?_
  · -- the types before: every constructor passes
    intro i' hi''
    have hi' : i' < LS.length := by omega
    simp only [List.getElem_zip]
    rw [run_bind _ _ a _ (forIn_yield' _ a _ _ (fun c => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)),
      (ordered.take (fpos LS i' + c)).toArray, c)) ?i0 ?istep)]
    case i0 => simp
    case istep =>
      intro c hc
      obtain ⟨k, hk, hfold, hcidx, hind, cty, hcty, htele⟩ := hpre i' hi' hi'' c hc
      obtain ⟨hp, hord'⟩ := hord i' hi' c hc k hfold
      have hck : cts[k]! = cts[k] := getElem!_pos cts k hk
      rw [hck] at hord'
      have hiT : i' < TN.length := by omega
      have hTNi : TN[i']! = TN[i'] := getElem!_pos TN i' hiT
      rw [hTNi] at hind hord'
      have hA : cts.toArray[k]? = some cts[k] := by simp [hk]
      have hpush : (ordered.take (fpos LS i' + c)).toArray.push (cts[k], TN[i']) =
          (ordered.take (fpos LS i' + (c + 1))).toArray := by
        rw [← hord', take_push _ _ hp, Nat.add_assoc]
      simp only [hfold, hA, L.Arena.addWord_of_lt (hcW _ (List.getElem_mem hk)), pure_bind]
      cases hci : cts[k].cidx <;> cases hiw : cts[k].induct
      · simp only [run_bind _ _ a _ hcty, run_bind _ _ a _ htele, beq_self_eq_true, ite_true, hpush]; rfl
      · simp only [run_bind _ _ a _ (hind _ hiw), beq_self_eq_true, ite_true,
          run_bind _ _ a _ hcty, run_bind _ _ a _ htele, hpush]; rfl
      · simp only [hcidx _ hci, beq_self_eq_true, ite_true, run_bind _ _ a _ hcty,
          run_bind _ _ a _ htele, hpush]; rfl
      · simp only [hcidx _ hci, run_bind _ _ a _ (hind _ hiw), beq_self_eq_true, ite_true,
          run_bind _ _ a _ hcty, run_bind _ _ a _ htele, hpush]; rfl
    simp only [fpos_succ LS i' hi']
    rfl
  · simp only [List.getElem_zip]
    refine StopsV.bind
      (P := fun (b : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat) × Array (IndCtorRec × NIdx) × Nat) =>
        ∃ w, b.1 = some (Sum.inl (RecordVerdict.invalid w))) ?_ ?_
    rotate_left
    · rintro ⟨r, arr⟩ ⟨w, hw⟩
      simp only at hw; subst hw
      exact .inl ⟨_, ⟨_, rfl, w, rfl⟩, rfl⟩
    refine StopsV.loop' _ a _ _ (fun c => ((none : Option (RecordVerdict ⊕ List (IndCtorRec × NIdx) × Nat)),
      (ordered.take (fpos LS i + c)).toArray, c)) (by simp) c hc _ ?_ ?_
    · intro c' hc'
      have hc'' : c' < LS[i].length := by omega
      obtain ⟨k, hk, hfold, hcidx, hind, cty, hcty, htele⟩ := hpre' c' hc'
      obtain ⟨hp, hord'⟩ := hord i hi c' hc'' k hfold
      have hck : cts[k]! = cts[k] := getElem!_pos cts k hk
      rw [hck] at hord'
      have hiT : i < TN.length := by omega
      have hTNi : TN[i]! = TN[i] := getElem!_pos TN i hiT
      rw [hTNi] at hind hord'
      have hA : cts.toArray[k]? = some cts[k] := by simp [hk]
      have hpush : (ordered.take (fpos LS i + c')).toArray.push (cts[k], TN[i]) =
          (ordered.take (fpos LS i + (c' + 1))).toArray := by
        rw [← hord', take_push _ _ hp, Nat.add_assoc]
      simp only [hfold, hA, L.Arena.addWord_of_lt (hcW _ (List.getElem_mem hk)), pure_bind]
      cases hci : cts[k].cidx <;> cases hiw : cts[k].induct
      · simp only [run_bind _ _ a _ hcty, run_bind _ _ a _ htele, beq_self_eq_true, ite_true, hpush]; rfl
      · simp only [run_bind _ _ a _ (hind _ hiw), beq_self_eq_true, ite_true,
          run_bind _ _ a _ hcty, run_bind _ _ a _ htele, hpush]; rfl
      · simp only [hcidx _ hci, beq_self_eq_true, ite_true, run_bind _ _ a _ hcty,
          run_bind _ _ a _ htele, hpush]; rfl
      · simp only [hcidx _ hci, run_bind _ _ a _ (hind _ hiw), beq_self_eq_true, ite_true,
          run_bind _ _ a _ hcty, run_bind _ _ a _ htele, hpush]; rfl
    · -- the failing constructor
      unfold StopsV
      have hiT : i < TN.length := by omega
      have hTNi : TN[i]! = TN[i] := getElem!_pos TN i hiT
      rw [hTNi] at hfail
      obtain ⟨xn, hxn⟩ := hLSr LS[i] (List.getElem_mem hi) LS[i][c] (List.getElem_mem hc)
      obtain ⟨xT, hxT⟩ := hTNr TN[i] (List.getElem_mem hiT)
      simp only [CtorFail, ctorIxOf] at hfail
      rcases hfail with hnone | ⟨k, hfold, hk, hfl⟩
      · simp only [hnone]
        refine .inl ⟨?_, ?_, ?_⟩
        rotate_right
        rw [run_bind _ _ a _ hxn]; rfl
        all_goals exact ⟨_, rfl, _, rfl⟩
      have hA : cts.toArray[k]? = some cts[k] := by simp [hk]
      simp only [hfold, hA]
      rcases hfl with ⟨ci, hci, hne⟩ | ⟨hcidx, ⟨iw, iwn, hiw, hiwn, hne⟩ | ⟨iw, ce, hiw, hce, hcl⟩ |
        ⟨hind, ⟨ce, hce, hcl⟩ | ⟨cty, tele, hcty, htele, hne⟩⟩⟩
      · simp only [hci, beq_iff_eq, hne, ite_false]
        refine .inl ⟨?_, ?_, ?_⟩
        rotate_right
        rw [run_bind _ _ a _ hxn, run_bind _ _ a _ hxT]; rfl
        all_goals exact ⟨_, rfl, _, rfl⟩
      · obtain ⟨xi, hxi⟩ := hRN iw iwn (name_run hiwn).1
        have hci' : ∀ ci, cts[k].cidx = some ci → (ci == c) = true := fun ci h => by simp [hcidx ci h]
        rcases hci : cts[k].cidx with _ | ci
        · simp only [hiw, run_bind _ _ a _ hiwn, beq_iff_eq, hne, ite_false]
          refine .inl ⟨?_, ?_, ?_⟩
          rotate_right
          rw [run_bind _ _ a _ hxn, run_bind _ _ a _ hxi, run_bind _ _ a _ hxT]; rfl
          all_goals exact ⟨_, rfl, _, rfl⟩
        · simp only [hci' ci hci, ite_true, hiw, run_bind _ _ a _ hiwn, beq_iff_eq, hne, ite_false]
          refine .inl ⟨?_, ?_, ?_⟩
          rotate_right
          rw [run_bind _ _ a _ hxn, run_bind _ _ a _ hxi, run_bind _ _ a _ hxT]; rfl
          all_goals exact ⟨_, rfl, _, rfl⟩
      · -- the `induct` does not read
        have hci' : ∀ ci, cts[k].cidx = some ci → (ci == c) = true := fun ci h => by simp [hcidx ci h]
        rcases hci : cts[k].cidx with _ | ci
        · simp only [hiw, run_bind_err' hce]
          exact .inr ⟨ce, rfl, hcl⟩
        · simp only [hci' ci hci, ite_true, hiw, run_bind_err' hce]
          exact .inr ⟨ce, rfl, hcl⟩
      · -- the type does not read
        have hci' : ∀ ci, cts[k].cidx = some ci → (ci == c) = true := fun ci h => by simp [hcidx ci h]
        rcases hci : cts[k].cidx with _ | ci <;> rcases hiw : cts[k].induct with _ | iw
        · simp only [run_bind_err' hce]
          exact .inr ⟨ce, rfl, hcl⟩
        · simp only [run_bind _ _ a _ (hind iw hiw), beq_self_eq_true, ite_true, run_bind_err' hce]
          exact .inr ⟨ce, rfl, hcl⟩
        · simp only [hci' ci hci, ite_true, run_bind_err' hce]
          exact .inr ⟨ce, rfl, hcl⟩
        · simp only [hci' ci hci, ite_true, run_bind _ _ a _ (hind iw hiw), beq_self_eq_true,
            run_bind_err' hce]
          exact .inr ⟨ce, rfl, hcl⟩
      · have hci' : ∀ ci, cts[k].cidx = some ci → (ci == c) = true := fun ci h => by simp [hcidx ci h]
        have hiw' : ∀ iw, cts[k].induct = some iw → (TN[i] == TN[i]) = true := fun _ _ => by simp
        have htl : (nPd + cts[k].numFields == tele) = false := by simp [hne]
        simp only [L.Arena.addWord_of_lt (hcW _ (List.getElem_mem hk)), pure_bind]
        rcases hci : cts[k].cidx with _ | ci <;> rcases hiw : cts[k].induct with _ | iw
        · simp only [run_bind _ _ a _ hcty, run_bind _ _ a _ htele, beq_iff_eq, hne, ite_false]
          refine .inl ⟨?_, ?_, ?_⟩
          rotate_right
          rw [run_bind _ _ a _ hxn]; rfl
          all_goals exact ⟨_, rfl, _, rfl⟩
        · simp only [run_bind _ _ a _ (hind iw hiw), ite_true,
            run_bind _ _ a _ hcty, run_bind _ _ a _ htele, beq_iff_eq, hne, ite_false]
          refine .inl ⟨?_, ?_, ?_⟩
          rotate_right
          rw [run_bind _ _ a _ hxn]; rfl
          all_goals exact ⟨_, rfl, _, rfl⟩
        · simp only [hci' ci hci, ite_true, run_bind _ _ a _ hcty, run_bind _ _ a _ htele, beq_iff_eq, hne, ite_false]
          refine .inl ⟨?_, ?_, ?_⟩
          rotate_right
          rw [run_bind _ _ a _ hxn]; rfl
          all_goals exact ⟨_, rfl, _, rfl⟩
        · simp only [hci' ci hci, ite_true, run_bind _ _ a _ (hind iw hiw),
            run_bind _ _ a _ hcty, run_bind _ _ a _ htele, beq_iff_eq, hne, ite_false]
          refine .inl ⟨?_, ?_, ?_⟩
          rotate_right
          rw [run_bind _ _ a _ hxn]; rfl
          all_goals exact ⟨_, rfl, _, rfl⟩

/-- **Where `vi_order` stops**, on the memory `m` it was called from: constructor `c` of type `k`
fails the twin's checks, every constructor before passes them (`order_ref`'s form). -/
def OrderFailW (st : StateD) (a : AState) (cts : List IndCtorRec) (m : Mem) (to tn tyn fo cno : Word)
    (np fuel : Nat) : Prop :=
  ∃ k, k < tn.toNat ∧ ∃ c, c < cntF m to k ∧
    (∀ k', k' < k → ∀ c', c' < cntF m to k' → ∃ kk,
      CtorOK st a cts (islice m cno.toNat cts.length) (decI (wd m IFL (fo.toNat + psum m to k' + c')))
        c' (decI (wd m IFL (tyn.toNat + k'))) np fuel kk) ∧
    (∀ c', c' < c → ∃ kk,
      CtorOK st a cts (islice m cno.toNat cts.length) (decI (wd m IFL (fo.toNat + psum m to k + c')))
        c' (decI (wd m IFL (tyn.toNat + k))) np fuel kk) ∧
    CtorFail st a cts (islice m cno.toNat cts.length) (decI (wd m IFL (fo.toNat + psum m to k + c)))
      c (decI (wd m IFL (tyn.toNat + k))) np fuel

/-- **`OrderFailW` is the twin's `OrderFail`** on the lists the validation's lookups returned: the
type names `TN`, the listed constructor names `LS` (flattened at `fo`), the constructor names `CN`
(as `validate_ref` relates them). -/
theorem orderFail_of_W {st : StateD} {a : AState} {cts : List IndCtorRec} {m : Mem}
    {to tn tyn fo cno : Word} {np fuel : Nat} {TN : List NIdx} {LS : List (List NIdx)} {CN : List NIdx}
    (hO : OrderFailW st a cts m to tn tyn fo cno np fuel) (hlen : LS.length = tn.toNat)
    (hps : ∀ i, i ≤ LS.length → psum m to i = fpos LS i)
    (hcnt : ∀ k (hk : k < LS.length), cntF m to k = LS[k].length)
    (hnn : ∀ i (hi : i < LS.length) c (hc : c < LS[i].length),
      LS[i][c] = decI (wd m IFL (fo.toNat + (fpos LS i + c))))
    (hTN : ∀ i, i < LS.length → TN[i]! = decI (wd m IFL (tyn.toNat + i)))
    (hCN : CN = islice m cno.toNat cts.length) :
    OrderFail st a cts CN TN LS np fuel := by
  obtain ⟨k, hk, c, hc, g1, g2, g3⟩ := hO
  subst hCN
  have hk' : k < LS.length := by omega
  rw [hcnt k hk'] at hc
  refine ⟨k, hk', c, hc, fun i' hi' hik c' hc' => ?_, fun c' hc' => ?_, ?_⟩
  · obtain ⟨kk, e⟩ := g1 i' hik c' (by rw [hcnt i' hi']; exact hc')
    rw [hps i' (by omega), Nat.add_assoc, ← hnn i' hi' c' hc', ← hTN i' hi'] at e
    exact ⟨kk, e⟩
  · obtain ⟨kk, e⟩ := g2 c' hc'
    rw [hps k (by omega), Nat.add_assoc, ← hnn k hk' c' (by omega), ← hTN k hk'] at e
    exact ⟨kk, e⟩
  · rw [hps k (by omega), Nat.add_assoc, ← hnn k hk' c hc, ← hTN k hk'] at g3
    exact g3

end L.Front.Ind
