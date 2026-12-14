module

public import ConAgua.Arena.Fold
public import ConAgua.Arena.LiftRefine
public import ConAgua.Arena.WriteSets
import ConAgua.Arena.DerRel
import ConAgua.Arena.AddWord
public import Std.Tactic.BVDecide.Normalize.Prop
import ConAgua.Arena.View
import ConAgua.Arena.IndView
import ConAgua.Arena.SimLib
public import ConAgua.Arena.DerRelBase
public import ConRon.Arena.ExprOps
import ConRon.Bridge.Rel
import ConAgua.L.WordOff

@[expose] public section

/-!
# `fold_entry` refines the arena's `foldPrefixFast` (con-leche task #670)

`LiftRefine.lean`'s proof for the ι hypotheses' prefix fold, by induction on L's fuel: if the
model `foldW n m h k r us rP fu` returns `x` and `m'` from `m` related to `a` by `ArenaD`, then
`foldPrefixGo (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat` from `a` returns `decE x`
in a state related to `m'`. The memo is the lift walk's (`liftC`, `lfSch`), so the memo probe
(`probe_ok`) and the lift memo's laws (`ArenaD.lmemo_set`, `ArenaD.lmemo_clear`) are
`LiftRefine.lean`'s.

The new piece is `prefix_node_b` (`pnb_ok`): a read-only loop down the spine, by induction on the
count left, the twin's `prefixNodeB` structural on it. It compares the head's name and levels with
the arguments `r`, `us` as words, the twin compares the handles `decI r`, `decI us`: the two agree
because both are handles (`HW r`, `HW us`, as the `const` record's fields are).

`foldProg_closed`: the fold writes what the lift walk writes (`liftA`, `liftC`).
-/

open ConRon.Arena ConLeche
open Std.WP
open scoped Lean.Order

namespace L.Arena

/-! ## The write set -/

/-- The functions of `foldProg`: the fold's own and `liftProg`'s. -/
def foldFns : List FnName :=
  ["prefix_node_b", "expr_view_ok", "fold_go", "fold_app", "fold_lam", "fold_forall", "fold_let",
    "fold_proj", "fold_entry"] ++ liftFns

theorem foldProg_closed : closedA foldProg liftA liftC foldFns = true := by decide +kernel

/-- **Every run of the fold changes only the lift walk's write set** (`liftA`, `liftC`). -/
theorem FoldProg.closed {p : Prog} (hp : FoldProg p) : closedA p liftA liftC foldFns = true :=
  closedW_of_agree foldProg_closed (hp.agree foldFns)

/-! ## `prefix_node_b` refines `prefixNodeB` -/

/-- A view that is not the tag's constructor: from the handle's tag (`EStore.tagOf_of_view`). -/
theorem view_tag_ne {a : AState} {e : Word} (he : HW e) {v : ENodeView}
    (hv : a.store.view (decE e) = some v) :
    (tagW e ≠ 0 → ∀ i, v ≠ .bvar i) ∧ (tagW e ≠ 3 → ∀ n us, v ≠ .const n us) ∧
    (tagW e ≠ 4 → ∀ f x, v ≠ .app f x) := by
  have ht := EStore.tagOf_of_view hv
  refine ⟨fun h0 i hi => h0 ?_, fun h3 n us hi => h3 ?_, fun h4 f x hi => h4 ?_⟩
  · subst hi; simp only [ENodeView.tagOf] at ht
    exact (decE_tag_eq e he 0 (by decide)).mp ht
  · subst hi; simp only [ENodeView.tagOf] at ht
    exact (decE_tag_const e he).mp ht
  · subst hi; simp only [ENodeView.tagOf] at ht
    exact (decE_tag_app e he).mp ht

/-- **The `prefix_node_b` loop refines `prefixNodeB`**, by induction on the count left: read-only,
the answer `b ≠ 0`. -/
theorem pnb_ok (m : Mem) (a : AState) (hR : ArenaR m a) (r us : Word) (hr : HW r) (hus : HW us) :
    ∀ (M n : Nat) (mw k e x b : Word), mw.toNat = M → HW e →
      pnbW.k_loop1 r us m (pnbW.loop1 n m mw k e x) = some b →
      (prefixNodeB (decI r) (decI us) M k.toNat (decE e)).run a = .ok (b != 0, a) := by
  intro M
  induction M with
  | zero =>
    intro n mw k e x b hM he h
    have hmw : mw = 0 := UInt64.toNat_inj.mp (by rw [hM]; rfl)
    cases n with
    | zero => simp [pnbW.loop1, pnbW.k_loop1.none] at h
    | succ n =>
    rw [pnbW.loop1.arm5 n m mw k e x hmw] at h
    by_cases h3 : tagW e ≠ 3
    · rw [pnbW.k_loop1.arm1 r us m _ e rfl h3] at h
      cases hev : evoW m e with
      | none => rw [hev, pnbW.k_expr_view_ok.none] at h; cases h
      | some u =>
      rw [hev, pnbW.k_expr_view_ok.arm1] at h
      obtain ⟨⟨v, hv⟩, -⟩ := evo_view m a hR e he u hev
      have hc := (view_tag_ne he hv).2.1 h3
      cases h
      rw [prefixNodeB]
      simp only [StateT.run_bind, view_run _ a v hv, except_ok_bind]
      cases v <;> first | (exact absurd rfl (hc _ _)) | rfl
    have h3' : tagW e = 3 := by simpa using h3
    by_cases hv1 : tierW e ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
    · rw [pnbW.k_loop1.abort1 r us m _ e rfl h3' hv1] at h; cases h
    by_cases hv2 : tcnt m CONST (tierW e) ≤ idxW e
    · rw [pnbW.k_loop1.abort2 r us m _ e rfl h3' hv1 hv2] at h; cases h
    obtain ⟨hvw, hn32, hu32⟩ := view_const_f m a hR e he ⟨hv1, UInt64.not_le.mp hv2⟩ h3'
    rw [prefixNodeB]
    simp only [StateT.run_bind, view_run _ a _ hvw, except_ok_bind]
    by_cases hn : tfld m CONST (tierW e) (idxW e) 0 = r
    · rw [pnbW.k_loop1.arm3 r us m _ e rfl h3' hv1 hv2 hn] at h
      cases h
      simp only [decI_beq _ _ hn32 hr, hn, decide_true, ↓reduceIte, decI_beq _ _ hu32 hus]
      by_cases hu : tfld m CONST (tierW e) (idxW e) 1 = us <;> simp [hu] <;> rfl
    · rw [pnbW.k_loop1.arm2 r us m _ e rfl h3' hv1 hv2 hn] at h
      cases h
      simp only [decI_beq _ _ hn32 hr, hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  | succ M ih =>
    intro n mw k e x b hM he h
    have hmw : mw ≠ 0 := fun h0 => by subst h0; simp at hM
    cases n with
    | zero => simp [pnbW.loop1, pnbW.k_loop1.none] at h
    | succ n =>
    have ret0 : ∀ e', pnbW.k_loop1 r us m (some (Sig.ret [0], e')) = some 0 := fun e' => by
      rw [pnbW.k_loop1.arm4 r us m _ e' (by simp)]; rfl
    by_cases h4 : tagW e ≠ 4
    · rw [pnbW.loop1.arm1 n m mw k e x hmw h4] at h
      cases hev : evoW m e with
      | none => rw [hev, pnbW.k_expr_view_ok_2.none, pnbW.k_loop1.none] at h; cases h
      | some u =>
      rw [hev, pnbW.k_expr_view_ok_2.arm1, ret0] at h
      cases h
      obtain ⟨⟨v, hv⟩, -⟩ := evo_view m a hR e he u hev
      have hc := (view_tag_ne he hv).2.2 h4
      rw [prefixNodeB]
      simp only [StateT.run_bind, view_run _ a v hv, except_ok_bind]
      cases v <;> first | (exact absurd rfl (hc _ _)) | rfl
    have h4' : tagW e = 4 := by simpa using h4
    by_cases hv1 : tierW e ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
    · rw [pnbW.loop1.abort1 n m mw k e x hmw h4' hv1] at h; simp [pnbW.k_loop1.none] at h
    by_cases hv2 : tcnt m APP (tierW e) ≤ idxA e
    · rw [pnbW.loop1.abort2 n m mw k e x hmw h4' hv1 hv2] at h; simp [pnbW.k_loop1.none] at h
    obtain ⟨hvw, hf32, ha32⟩ := view_app m a hR e he ⟨hv1, UInt64.not_le.mp hv2⟩ h4'
    rw [prefixNodeB]
    simp only [StateT.run_bind, view_run _ a _ hvw, except_ok_bind]
    -- the argument
    generalize hA : tfld m APP (tierW e) (idxA e) 1 = A at *
    by_cases g0 : tagW A ≠ 0
    · rw [pnbW.loop1.arm2 n m mw k e x hmw h4' hv1 hv2 (hA ▸ g0)] at h
      rw [hA] at h
      cases hev : evoW m A with
      | none => rw [hev, pnbW.k_expr_view_ok_2.none, pnbW.k_loop1.none] at h; cases h
      | some u =>
      rw [hev, pnbW.k_expr_view_ok_2.arm1, ret0] at h
      cases h
      obtain ⟨⟨v, hv⟩, -⟩ := evo_view m a hR A ha32 u hev
      have hc := (view_tag_ne ha32 hv).1 g0
      simp only [StateT.run_bind, view_run _ a v hv, except_ok_bind]
      cases v <;> first | (exact absurd rfl (hc _)) | rfl
    have g0' : tagW A = 0 := by simpa using g0
    by_cases hw1 : tierW A ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
    · rw [pnbW.loop1.abort3 n m mw k e x hmw h4' hv1 hv2 (hA ▸ g0') (hA ▸ hw1)] at h
      simp [pnbW.k_loop1.none] at h
    by_cases hw2 : tcnt m BVAR (tierW A) ≤ idxW A
    · rw [pnbW.loop1.abort4 n m mw k e x hmw h4' hv1 hv2 (hA ▸ g0') (hA ▸ hw1) (hA ▸ hw2)] at h
      simp [pnbW.k_loop1.none] at h
    have hbv := view_bvar m a hR A ha32 ⟨hw1, UInt64.not_le.mp hw2⟩ g0'
    simp only [StateT.run_bind, view_run _ a _ hbv, except_ok_bind]
    by_cases hi : tfld m BVAR (tierW A) (idxW A) 0 = k
    · by_cases hk : k + 1 = 0
      · rw [pnbW.loop1.abort5 n m mw k e x hmw h4' hv1 hv2 (hA ▸ g0') (hA ▸ hw1) (hA ▸ hw2)
          (hA ▸ hi) hk] at h
        simp [pnbW.k_loop1.none] at h
      rw [pnbW.loop1.arm4 n m mw k e x hmw h4' hv1 hv2 (hA ▸ g0') (hA ▸ hw1) (hA ▸ hw2)
        (hA ▸ hi) hk, hA] at h
      have hM' : (mw - 1).toNat = M := by
        have : (mw - 1).toNat = mw.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le _ _ (by
            have : (1 : Word).toNat ≤ mw.toNat := by
              have := hM; show 1 ≤ mw.toNat; omega
            exact UInt64.le_iff_toNat_le.mpr this)]
          rfl
        omega
      have := ih n (mw - 1) (k + 1) _ A b hM' hf32 h
      rw [L.toNat_add_one_of_ne k hk] at this
      simp only [hi, ↓reduceIte]
      exact this
    · rw [pnbW.loop1.arm3 n m mw k e x hmw h4' hv1 hv2 (hA ▸ g0') (hA ▸ hw1) (hA ▸ hw2)
        (hA ▸ hi), ret0] at h
      cases h
      have : ¬ (tfld m BVAR (tierW A) (idxW A) 0).toNat = k.toNat := fun e => hi (UInt64.toNat_inj.mp e)
      simp only [this, ↓reduceIte]
      rfl

/-- **`prefix_node_b`'s model refines `prefixNodeB`** (read-only). -/
theorem pnbW_ok (m : Mem) (a : AState) (hR : ArenaR m a) (r us : Word) (hr : HW r) (hus : HW us)
    (n : Nat) (rP k e pb : Word) (he : HW e) (h : pnbW n m r us rP k e = some pb) :
    (prefixNodeB (decI r) (decI us) rP.toNat k.toNat (decE e)).run a = .ok (pb != 0, a) := by
  cases n with
  | zero => simp [pnbW] at h
  | succ n =>
    rw [pnbW.arm1] at h
    exact pnb_ok m a hR r us hr hus _ (n + 1) rP k e 0 pb rfl he h

/-! ## The statements, by fuel -/

section walk
variable (r us rP : Word)

/-- What `fold_go`'s model at L fuel `n` and counter `fu` says about the arena walk at the twin
fuel `fu.toNat`. -/
def FGoOK (n : Nat) : Prop :=
  ∀ (m m' : Mem) (a : AState) (h k fu x : Word), ArenaD m a →
    h.toNat < 2 ^ 32 → foldW n m h k r us rP fu = some (x, m') →
    ∃ a', (foldPrefixGo (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat).run a =
      .ok (decE x, a') ∧ ArenaD m' a'

/-- The arena arm `arm` refines the L arm `armW` at `h`. -/
def FArmRef (n : Nat)
    (armW : Nat → Mem → Word → Word → Word → Word → Word → Word → Option (Word × Mem))
    (arm : AM EIdx) (m m' : Mem) (a : AState) (h k fu x : Word) : Prop :=
  armW n m h k r us rP fu = some (x, m') → ∃ a', arm.run a = .ok (decE x, a') ∧ ArenaD m' a'

/-- The same for the five arms, given the view checks of each. -/
def FArmOK (n : Nat) : Prop :=
  ∀ (m m' : Mem) (a : AState) (h k fu x : Word), ArenaD m a →
    h.toNat < 2 ^ 32 →
    (viewOKA m h → tagW h = 4 → FArmRef r us rP n foldAppW
      (foldArmApp (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decE (tfld m APP (tierW h) (idxA h) 0))
        (decE (tfld m APP (tierW h) (idxA h) 1))) m m' a h k fu x) ∧
    (viewOK m h LAM → tagW h = 5 → FArmRef r us rP n foldLamW
      (foldArmLam (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decE (tfld m LAM (tierW h) (idxW h) 0))
        (decE (tfld m LAM (tierW h) (idxW h) 1))) m m' a h k fu x) ∧
    (viewOK m h FORALL → tagW h = 6 → FArmRef r us rP n foldForallW
      (foldArmForallE (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decE (tfld m FORALL (tierW h) (idxW h) 0))
        (decE (tfld m FORALL (tierW h) (idxW h) 1))) m m' a h k fu x) ∧
    (viewOK m h LET → tagW h = 7 → FArmRef r us rP n foldLetW
      (foldArmLet (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decE (tfld m LET (tierW h) (idxW h) 0))
        (decE (tfld m LET (tierW h) (idxW h) 1))
        (decE (tfld m LET (tierW h) (idxW h) 2))) m m' a h k fu x) ∧
    (viewOK m h PROJ → tagW h = 9 → FArmRef r us rP n foldProjW
      (foldArmProj (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decI (tfld m PROJ (tierW h) (idxW h) 0))
        (tfld m PROJ (tierW h) (idxW h) 1).toNat
        (decE (tfld m PROJ (tierW h) (idxW h) 2))) m m' a h k fu x)

/-! ## The dispatcher -/

/-- The arena dispatcher's arms on a view (`foldPrefixGo`'s inner `match`), named. -/
def foldV (r : NIdx) (us : LsIdx) (rP F : Nat) (h : EIdx) (k : Nat) : ENodeView → AM EIdx
  | .bvar _ => pure h
  | .fvar _ _ => pure h
  | .sort _ => pure h
  | .const _ _ => pure h
  | .lit _ => pure h
  | .app a b => foldArmApp r us rP F h k a b
  | .lam ty body => foldArmLam r us rP F h k ty body
  | .forallE ty body => foldArmForallE r us rP F h k ty body
  | .letE ty val body => foldArmLet r us rP F h k ty val body
  | .proj n i sub => foldArmProj r us rP F h k n i sub

theorem fgoOK_succ (n : Nat) (ih : FArmOK r us rP n) : FGoOK r us rP (n + 1) := by
  intro m m' a h k fu x hA hh hb
  by_cases hfu : fu = 0
  · rw [foldW.abort1 n m h k r us rP fu hfu] at hb; cases hb
  have hd := derBW_ok m a hA.1 hA.2 h hh
  rw [L.toNat_eq_toNat_sub_one_add_one fu hfu, foldPrefixGo_succ, StateT.run_bind, derivedE_run]
  simp only [except_ok_bind]
  by_cases hcut : derBW m h < 32767 ∧ derBW m h ≤ k
  · rw [foldW.arm1 n m h k r us rP fu hfu hcut] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [hd, cut_iff] at hcut
    simp only [hcut, ↓reduceIte]
    exact ⟨a, rfl, hA⟩
  have hcut' := hcut
  rw [hd, cut_iff] at hcut'
  simp only [Bool.not_eq_true] at hcut'
  simp only [hcut', Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
  have hR := hA.1
  by_cases hs : tierW h ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
  · rw [foldW] at hb; simp [hfu, hcut, hs] at hb
  have vok : ∀ c0, ¬ tcnt m c0 (tierW h) ≤ idxW h → viewOK m h c0 :=
    fun c0 hc => ⟨hs, UInt64.not_le.mp hc⟩
  have pure_h : ∀ v, a.store.view (decE h) = some v → foldW (n + 1) m h k r us rP fu = some (h, m) →
      (∀ y : AState, (foldV (decI r) (decI us) rP.toNat (fu - 1).toNat (decE h) k.toNat v).run y =
        .ok (decE h, y)) →
      ∃ a', ((view (decE h)).run a >>= fun p =>
        (foldV (decI r) (decI us) rP.toNat (fu - 1).toNat (decE h) k.toNat p.1).run p.2) =
        Except.ok (decE x, a') ∧ ArenaD m' a' := by
    intro v hv hl hx
    rw [hl] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [view_run _ a v hv]
    exact ⟨a, hx a, hA⟩
  by_cases g0 : tagW h = 0
  · by_cases hc : tcnt m BVAR (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g0, hc] at hb
    exact pure_h _ (view_bvar m a hR h hh (vok BVAR hc) g0)
      (foldW.arm2 n m h k r us rP fu hfu hcut hs g0 hc) (fun _ => rfl)
  by_cases g4 : tagW h = 4
  · by_cases hc : tcnt m APP (tierW h) ≤ idxA h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g4, hc] at hb
    rw [view_run _ a _ (view_app m a hR h hh ⟨hs, UInt64.not_le.mp hc⟩ g4).1]
    rw [foldW.arm3 n m h k r us rP fu hfu hcut hs g0 g4 hc] at hb
    exact (ih m m' a h k (fu - 1) x hA hh).1 ⟨hs, UInt64.not_le.mp hc⟩ g4 hb
  by_cases g5 : tagW h = 5
  · by_cases hc : tcnt m LAM (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g5, hc] at hb
    rw [view_run _ a _ (view_lam m a hR h hh (vok LAM hc) g5).1]
    rw [foldW.arm4 n m h k r us rP fu hfu hcut hs g0 g4 g5 hc] at hb
    exact (ih m m' a h k (fu - 1) x hA hh).2.1 (vok LAM hc) g5 hb
  by_cases g6 : tagW h = 6
  · by_cases hc : tcnt m FORALL (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g6, hc] at hb
    rw [view_run _ a _ (view_forall m a hR h hh (vok FORALL hc) g6).1]
    rw [foldW.arm5 n m h k r us rP fu hfu hcut hs g0 g4 g5 g6 hc] at hb
    exact (ih m m' a h k (fu - 1) x hA hh).2.2.1 (vok FORALL hc) g6 hb
  by_cases g7 : tagW h = 7
  · by_cases hc : tcnt m LET (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g7, hc] at hb
    rw [view_run _ a _ (view_let m a hR h hh (vok LET hc) g7).1]
    rw [foldW.arm6 n m h k r us rP fu hfu hcut hs g0 g4 g5 g6 g7 hc] at hb
    exact (ih m m' a h k (fu - 1) x hA hh).2.2.2.1 (vok LET hc) g7 hb
  by_cases g9 : tagW h = 9
  · by_cases hc : tcnt m PROJ (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g9, hc] at hb
    rw [view_run _ a _ (view_proj m a hR h hh (vok PROJ hc) g9).1]
    rw [foldW.arm7 n m h k r us rP fu hfu hcut hs g0 g4 g5 g6 g7 g9 hc] at hb
    exact (ih m m' a h k (fu - 1) x hA hh).2.2.2.2 (vok PROJ hc) g9 hb
  by_cases g1 : tagW h = 1
  · by_cases hc : tcnt m FVAR (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g1, hc] at hb
    obtain ⟨_, _, hv⟩ := view_fvar m a hR h hh (vok FVAR hc) g1
    exact pure_h _ hv (foldW.arm8 n m h k r us rP fu hfu hcut hs g0 g4 g5 g6 g7 g9 g1 hc) (fun _ => rfl)
  by_cases g2 : tagW h = 2
  · by_cases hc : tcnt m SORT (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g2, hc] at hb
    obtain ⟨_, hv⟩ := view_sort m a hR h hh (vok SORT hc) g2
    exact pure_h _ hv (foldW.arm9 n m h k r us rP fu hfu hcut hs g0 g4 g5 g6 g7 g9 g1 g2 hc) (fun _ => rfl)
  by_cases g3 : tagW h = 3
  · by_cases hc : tcnt m CONST (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g3, hc] at hb
    obtain ⟨_, _, hv⟩ := view_const m a hR h hh (vok CONST hc) g3
    exact pure_h _ hv (foldW.arm10 n m h k r us rP fu hfu hcut hs g0 g4 g5 g6 g7 g9 g1 g2 g3 hc) (fun _ => rfl)
  by_cases g8 : tagW h = 8
  · by_cases hc : tcnt m LIT (tierW h) ≤ idxW h
    · rw [foldW] at hb; simp [hfu, hcut, hs, g8, hc] at hb
    obtain ⟨_, hv⟩ := view_lit m a hR h hh (vok LIT hc) g8
    exact pure_h _ hv (foldW.arm11 n m h k r us rP fu hfu hcut hs g0 g4 g5 g6 g7 g9 g1 g2 g3 g8 hc) (fun _ => rfl)
  rw [foldW] at hb; simp [hfu, hcut, hs, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9] at hb

end walk

/-! ## The arms -/

/-- **The tail of every arm**: intern the node (`op`, refined by the model `mkr`) and record it in
the memo (the shared continuation `foldAppW.k_intern_bvar`). -/
theorem ftail_ok (op : AM EIdx) (mkr : Option (Word × Mem)) (a₂ : AState) (h c r : Word) (m' : Mem)
    (hh : h.toNat < 2 ^ 32)
    (hmk : ∀ r₃ m₃, mkr = some (r₃, m₃) →
      AM.ok op a₂ ∧ ArenaD m₃ (AM.st op a₂) ∧ AM.res op a₂ = decE r₃)
    (hb : foldAppW.k_intern_bvar h c mkr = some (r, m')) :
    ∃ a', (do let r ← op; liftSet (decE h, c.toNat) r; pure r : AM EIdx).run a₂ =
      .ok (decE r, a') ∧ ArenaD m' a' := by
  cases h3 : mkr with
  | none => rw [h3, foldAppW.k_intern_bvar.none] at hb; cases hb
  | some q =>
    obtain ⟨r₃, m₃⟩ := q
    rw [h3] at hb
    by_cases hr : mfindG lfSch m₃ h c = []
    · rw [foldAppW.k_intern_bvar.abort1 h c r₃ m₃ hr] at hb; cases hb
    rw [foldAppW.k_intern_bvar.arm1 h c r₃ m₃ hr] at hb
    cases h4 : mputG lfSch m₃ h c r₃ ((mfindG lfSch m₃ h c).headD 0)
        ((mfindG lfSch m₃ h c).tail.headD 0) with
    | none => rw [h4, foldAppW.k_lf_put.none] at hb; cases hb
    | some m₄ =>
      rw [h4, foldAppW.k_lf_put.arm1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hs : msetG lfSch m₃ h c r₃ = some m₄ := by rw [msetG, ite_eq_right hr]; exact h4
      obtain ⟨hok, hA₃, hres⟩ := hmk r₃ m₃ h3
      refine ⟨_, ?_, ArenaD.lmemo_set m₃ m₄ _ hA₃ h c r₃ hh hs⟩
      simp only [StateT.run_bind, AM.run_of_ok _ _ hok, hres, except_ok_bind, liftSet_run]; rfl

section arms
variable (r us rP : Word) (hr : HW r) (hus : HW us) (n : Nat) (ih : FGoOK r us rP n) (m m' : Mem)
  (a : AState) (hA : ArenaD m a) (h k fu x : Word) (hh : h.toNat < 2 ^ 32)
include ih hA hh

theorem fappArm_ok (hv : viewOKA m h) (hg : tagW h = 4) :
    FArmRef r us rP (n + 1) foldAppW
      (foldArmApp (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decE (tfld m APP (tierW h) (idxA h) 0))
        (decE (tfld m APP (tierW h) (idxA h) 1))) m m' a h k fu x := by
  intro hb
  obtain ⟨-, hfw, haw⟩ := view_app m a hA.1 h hh hv hg
  rw [foldArmApp]
  refine probe_ok _ _ m m' a hA h k x hh (foldAppW.arm1 n m h k r us rP fu)
    (fun hr0 => foldAppW.abort1 n m h k r us rP fu hr0) (fun hr0 hh0 hb => ?_) hb
  rw [foldAppW.arm2 n m h k r us rP fu hr0 hh0] at hb
  cases hp : pnbW n m r us rP k h with
  | none => rw [hp, foldAppW.k_prefix_node_b.none] at hb; cases hb
  | some pb =>
  rw [hp] at hb
  have hrun := pnbW_ok m a hA.1 r us hr hus n rP k h pb hh hp
  rw [StateT.run_bind, hrun, except_ok_bind]
  by_cases hpb : pb = 0
  · rw [foldAppW.k_prefix_node_b.arm2 n h k r us rP fu m pb hpb] at hb
    simp only [hpb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases h1 : foldW n m (tfld m APP (tierW h) (idxA h) 0) k r us rP fu with
    | none => rw [h1, foldAppW.k_fold_go.none] at hb; cases hb
    | some p =>
    obtain ⟨y, m₁⟩ := p
    rw [h1, foldAppW.k_fold_go.arm1] at hb
    cases h2 : foldW n m₁ (tfld m APP (tierW h) (idxA h) 1) k r us rP fu with
    | none => rw [h2, foldAppW.k_fold_go_2.none] at hb; cases hb
    | some q =>
    obtain ⟨z, m₂⟩ := q
    rw [h2, foldAppW.k_fold_go_2.arm1] at hb
    obtain ⟨a₁, ha₁, hA₁⟩ := ih m m₁ a _ k fu y hA hfw h1
    obtain ⟨a₂, ha₂, hA₂⟩ := ih m₁ m₂ a₁ _ k fu z hA₁ haw h2
    obtain ⟨a', h3, h4⟩ := ftail_ok _ _ a₂ h k x m' hh (fun r₃ m₃ h => mkApp_ok m₂ a₂ hA₂ y z r₃ m₃ h) hb
    exact ⟨a', by simp only [StateT.run_bind, ha₁, ha₂, except_ok_bind]; exact h3, h4⟩
  · by_cases ho : k + rP < k
    · rw [foldAppW.k_prefix_node_b.abort1 n h k r us rP fu m pb hpb ho] at hb; cases hb
    rw [foldAppW.k_prefix_node_b.arm1 n h k r us rP fu m pb hpb ho] at hb
    have hpb' : (pb != 0) = true := by simpa using hpb
    have hlt : k.toNat + rP.toNat < 2 ^ 64 := by
      have := (k + rP).toNat_lt; rw [L.toNat_add_of_not_lt ho] at this; exact this
    simp only [hpb', ↓reduceIte, addWord_of_lt hlt, pure_bind, ← L.toNat_add_of_not_lt ho]
    exact ftail_ok _ _ a h k x m' hh (fun r₃ m₃ h => internBVar_D m a hA _ r₃ m₃ h) hb

theorem flamArm_ok (hv : viewOK m h LAM) (hg : tagW h = 5) :
    FArmRef r us rP (n + 1) foldLamW
      (foldArmLam (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decE (tfld m LAM (tierW h) (idxW h) 0))
        (decE (tfld m LAM (tierW h) (idxW h) 1))) m m' a h k fu x := by
  intro hb
  by_cases hc1 : k + 1 = 0
  · rw [foldLamW.abort1 n m h k r us rP fu hc1] at hb; cases hb
  obtain ⟨-, hfw, haw⟩ := view_lam m a hA.1 h hh hv hg
  rw [foldArmLam]
  refine probe_ok _ _ m m' a hA h k x hh (foldLamW.arm1 n m h k r us rP fu hc1)
    (fun hr0 => foldLamW.abort2 n m h k r us rP fu hc1 hr0) (fun hr0 hh0 hb => ?_) hb
  rw [foldLamW.arm2 n m h k r us rP fu hc1 hr0 hh0] at hb
  cases h1 : foldW n m (tfld m LAM (tierW h) (idxW h) 0) k r us rP fu with
  | none => rw [h1, foldLamW.k_fold_go.none] at hb; cases hb
  | some p =>
  obtain ⟨y, m₁⟩ := p
  rw [h1, foldLamW.k_fold_go.arm1] at hb
  cases h2 : foldW n m₁ (tfld m LAM (tierW h) (idxW h) 1) (k + 1) r us rP fu with
  | none => rw [h2, foldLamW.k_fold_go_2.none] at hb; cases hb
  | some q =>
  obtain ⟨z, m₂⟩ := q
  rw [h2, foldLamW.k_fold_go_2.arm1] at hb
  obtain ⟨a₁, ha₁, hA₁⟩ := ih m m₁ a _ k fu y hA hfw h1
  obtain ⟨a₂, ha₂, hA₂⟩ := ih m₁ m₂ a₁ _ (k + 1) fu z hA₁ haw h2
  rw [L.toNat_add_one_of_ne k hc1] at ha₂
  obtain ⟨a', h3, h4⟩ := ftail_ok _ _ a₂ h k x m' hh (fun r₃ m₃ h => mkLam_ok m₂ a₂ hA₂ y z r₃ m₃ h) hb
  exact ⟨a', by simp only [StateT.run_bind, ha₁, ha₂, except_ok_bind]; exact h3, h4⟩

theorem fforallArm_ok (hv : viewOK m h FORALL) (hg : tagW h = 6) :
    FArmRef r us rP (n + 1) foldForallW
      (foldArmForallE (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decE (tfld m FORALL (tierW h) (idxW h) 0))
        (decE (tfld m FORALL (tierW h) (idxW h) 1))) m m' a h k fu x := by
  intro hb
  by_cases hc1 : k + 1 = 0
  · rw [foldForallW.abort1 n m h k r us rP fu hc1] at hb; cases hb
  obtain ⟨-, hfw, haw⟩ := view_forall m a hA.1 h hh hv hg
  rw [foldArmForallE]
  refine probe_ok _ _ m m' a hA h k x hh (foldForallW.arm1 n m h k r us rP fu hc1)
    (fun hr0 => foldForallW.abort2 n m h k r us rP fu hc1 hr0) (fun hr0 hh0 hb => ?_) hb
  rw [foldForallW.arm2 n m h k r us rP fu hc1 hr0 hh0] at hb
  cases h1 : foldW n m (tfld m FORALL (tierW h) (idxW h) 0) k r us rP fu with
  | none => rw [h1, foldForallW.k_fold_go.none] at hb; cases hb
  | some p =>
  obtain ⟨y, m₁⟩ := p
  rw [h1, foldForallW.k_fold_go.arm1] at hb
  cases h2 : foldW n m₁ (tfld m FORALL (tierW h) (idxW h) 1) (k + 1) r us rP fu with
  | none => rw [h2, foldForallW.k_fold_go_2.none] at hb; cases hb
  | some q =>
  obtain ⟨z, m₂⟩ := q
  rw [h2, foldForallW.k_fold_go_2.arm1] at hb
  obtain ⟨a₁, ha₁, hA₁⟩ := ih m m₁ a _ k fu y hA hfw h1
  obtain ⟨a₂, ha₂, hA₂⟩ := ih m₁ m₂ a₁ _ (k + 1) fu z hA₁ haw h2
  rw [L.toNat_add_one_of_ne k hc1] at ha₂
  obtain ⟨a', h3, h4⟩ := ftail_ok _ _ a₂ h k x m' hh
    (fun r₃ m₃ h => mkForall_ok m₂ a₂ hA₂ y z r₃ m₃ h) hb
  exact ⟨a', by simp only [StateT.run_bind, ha₁, ha₂, except_ok_bind]; exact h3, h4⟩

theorem fletArm_ok (hv : viewOK m h LET) (hg : tagW h = 7) :
    FArmRef r us rP (n + 1) foldLetW
      (foldArmLet (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decE (tfld m LET (tierW h) (idxW h) 0))
        (decE (tfld m LET (tierW h) (idxW h) 1))
        (decE (tfld m LET (tierW h) (idxW h) 2))) m m' a h k fu x := by
  intro hb
  by_cases hc1 : k + 1 = 0
  · rw [foldLetW.abort1 n m h k r us rP fu hc1] at hb; cases hb
  obtain ⟨-, htw, hvw, hbw⟩ := view_let m a hA.1 h hh hv hg
  rw [foldArmLet]
  refine probe_ok _ _ m m' a hA h k x hh (foldLetW.arm1 n m h k r us rP fu hc1)
    (fun hr0 => foldLetW.abort2 n m h k r us rP fu hc1 hr0) (fun hr0 hh0 hb => ?_) hb
  rw [foldLetW.arm2 n m h k r us rP fu hc1 hr0 hh0] at hb
  cases h1 : foldW n m (tfld m LET (tierW h) (idxW h) 0) k r us rP fu with
  | none => rw [h1, foldLetW.k_fold_go.none] at hb; cases hb
  | some p =>
  obtain ⟨y, m₁⟩ := p
  rw [h1, foldLetW.k_fold_go.arm1] at hb
  cases h2 : foldW n m₁ (tfld m LET (tierW h) (idxW h) 1) k r us rP fu with
  | none => rw [h2, foldLetW.k_fold_go_2.none] at hb; cases hb
  | some q =>
  obtain ⟨z, m₂⟩ := q
  rw [h2, foldLetW.k_fold_go_2.arm1] at hb
  cases h3 : foldW n m₂ (tfld m LET (tierW h) (idxW h) 2) (k + 1) r us rP fu with
  | none => rw [h3, foldLetW.k_fold_go_3.none] at hb; cases hb
  | some o =>
  obtain ⟨w, m₃⟩ := o
  rw [h3, foldLetW.k_fold_go_3.arm1] at hb
  obtain ⟨a₁, ha₁, hA₁⟩ := ih m m₁ a _ k fu y hA htw h1
  obtain ⟨a₂, ha₂, hA₂⟩ := ih m₁ m₂ a₁ _ k fu z hA₁ hvw h2
  obtain ⟨a₃, ha₃, hA₃⟩ := ih m₂ m₃ a₂ _ (k + 1) fu w hA₂ hbw h3
  rw [L.toNat_add_one_of_ne k hc1] at ha₃
  obtain ⟨a', h4, h5⟩ := ftail_ok _ _ a₃ h k x m' hh
    (fun r₄ m₄ h => mkLet_ok m₃ a₃ hA₃ y z w r₄ m₄ h) hb
  exact ⟨a', by simp only [StateT.run_bind, ha₁, ha₂, ha₃, except_ok_bind]; exact h4, h5⟩

theorem fprojArm_ok (hv : viewOK m h PROJ) (hg : tagW h = 9) :
    FArmRef r us rP (n + 1) foldProjW
      (foldArmProj (decI r) (decI us) rP.toNat fu.toNat (decE h) k.toNat
        (decI (tfld m PROJ (tierW h) (idxW h) 0))
        (tfld m PROJ (tierW h) (idxW h) 1).toNat
        (decE (tfld m PROJ (tierW h) (idxW h) 2))) m m' a h k fu x := by
  intro hb
  obtain ⟨-, -, hew⟩ := view_proj m a hA.1 h hh hv hg
  rw [foldArmProj]
  refine probe_ok _ _ m m' a hA h k x hh (foldProjW.arm1 n m h k r us rP fu)
    (fun hr0 => foldProjW.abort1 n m h k r us rP fu hr0) (fun hr0 hh0 hb => ?_) hb
  rw [foldProjW.arm2 n m h k r us rP fu hr0 hh0] at hb
  cases h1 : foldW n m (tfld m PROJ (tierW h) (idxW h) 2) k r us rP fu with
  | none => rw [h1, foldProjW.k_fold_go.none] at hb; cases hb
  | some p =>
  obtain ⟨y, m₁⟩ := p
  rw [h1, foldProjW.k_fold_go.arm1] at hb
  obtain ⟨a₁, ha₁, hA₁⟩ := ih m m₁ a _ k fu y hA hew h1
  obtain ⟨a', h3, h4⟩ := ftail_ok _ _ a₁ h k x m' hh
    (fun r₃ m₃ h => mkProj_ok m₁ a₁ hA₁ _ _ y r₃ m₃ h) hb
  exact ⟨a', by simp only [StateT.run_bind, ha₁, except_ok_bind]; exact h3, h4⟩

end arms

theorem farmOK_succ (r us rP : Word) (hr : HW r) (hus : HW us) (n : Nat) (ih : FGoOK r us rP n) :
    FArmOK r us rP (n + 1) := by
  intro m m' a h k fu x hA hh
  exact ⟨fappArm_ok r us rP hr hus n ih m m' a hA h k fu x hh,
    flamArm_ok r us rP n ih m m' a hA h k fu x hh, fforallArm_ok r us rP n ih m m' a hA h k fu x hh,
    fletArm_ok r us rP n ih m m' a hA h k fu x hh, fprojArm_ok r us rP n ih m m' a hA h k fu x hh⟩

/-- **The model of `fold_go` refines `foldPrefixGo`** at every fuel. -/
theorem foldOK (r us rP : Word) (hr : HW r) (hus : HW us) (n : Nat) :
    FGoOK r us rP n ∧ FArmOK r us rP n := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ _ _ _ _ _ hb => by simp [foldW] at hb,
      fun _ _ _ _ _ _ _ _ _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    intro _ _ hb <;> simp [foldAppW, foldLamW, foldForallW, foldLetW, foldProjW] at hb
  | succ n ih => exact ⟨fgoOK_succ r us rP n ih.2, farmOK_succ r us rP hr hus n ih.1⟩

/-! ## The entry `fold_entry` refines `foldPrefixFast` -/

theorem foldFast_run (F : Nat) (r : NIdx) (us : LsIdx) (rP : Nat) (e : EIdx) (k : Nat) (a : AState) :
    (foldPrefixFast F r us rP e k).run a =
      ((foldPrefixGo r us rP F e k).run (withLC a ∅) >>= fun p => .ok (p.1, withLC p.2 ∅)) := by
  simp only [foldPrefixFast, StateT.run_bind, liftClear_run, except_ok_bind]
  cases (foldPrefixGo r us rP F e k).run (withLC a ∅) <;> rfl

/-- The entry's mask keeps the handle. -/
theorem decE_mask32 (x : Word) : decE (x &&& 4294967295) = decE x := by
  simp only [decE]
  congr 1
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_and]
  have : (4294967295 : Word).toNat = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem hw_mask32 (x : Word) : HW (x &&& 4294967295) := by
  unfold HW
  rw [UInt64.toNat_and]
  have : (4294967295 : Word).toNat = 2 ^ 32 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

/-- **The model of `fold_entry` refines `foldPrefixFast`** at the counter's fuel `f.toNat`. -/
theorem foldEntryW_correct (n : Nat) (m m' : Mem) (a : AState) (hA : ArenaD m a)
    (r us rP h k f x : Word) (hh : h.toNat < 2 ^ 32) (hr : HW r) (hus : HW us)
    (hb : foldEntryW (n + 1) m r us rP h k f = some (x, m')) :
    ∃ a', (foldPrefixFast f.toNat (decI r) (decI us) rP.toNat (decE h) k.toNat).run a =
      .ok (decE x, a') ∧ ArenaD m' a' ∧ HW x := by
  have hcs : lfSch.cs = 42 := rfl
  by_cases h0 : rdW (m.arr64 CTL) 42 + 2 = 0
  · rw [foldEntryW.abort1 n m r us rP h k f (by rw [hcs]; exact h0)] at hb; cases hb
  rw [foldEntryW.arm1 n m r us rP h k f (by rw [hcs]; exact h0)] at hb
  have hA₀ := ArenaD.lmemo_clear m a hA h0
  cases hw : foldW n (mclearG lfSch m) h k r us rP f with
  | none => rw [hw, foldEntryW.k_fold_go.none] at hb; cases hb
  | some p =>
    obtain ⟨x₁, m₁⟩ := p
    by_cases h1 : rdW (m₁.arr64 CTL) 42 + 2 = 0
    · rw [hw, foldEntryW.k_fold_go.abort1 x₁ m₁ (by rw [hcs]; exact h1)] at hb; cases hb
    rw [hw, foldEntryW.k_fold_go.arm1 x₁ m₁ (by rw [hcs]; exact h1), Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨a₁, ha₁, hA₁⟩ := (foldOK r us rP hr hus n).1 _ _ _ h k f x₁ hA₀ hh hw
    exact ⟨_, by rw [foldFast_run, ha₁, decE_mask32]; rfl, ArenaD.lmemo_clear m₁ a₁ hA₁ h1,
      hw_mask32 x₁⟩

/-- **`fold_entry(r, us, rP, h, k, f)` refines the arena's `foldPrefixFast f r us rP h k` under
`ArenaD`**: if the L walk returns, the arena walk at the counter's fuel `f.toNat` succeeds with the
same handle, in a related state, at every L fuel; the result is a handle. -/
@[refines ConRon.Arena.foldPrefixFast]
theorem foldEntry_refines (p : Prog) (hp : FoldProg p) (n : Nat) (s₀ : St) (a₀ : AState)
    (hA : ArenaD s₀.mem a₀) (r us rP h k f : Word) (hh : h.toNat < 2 ^ 32) (hr : HW r)
    (hus : HW us) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p (n + 1)) "fold_entry" [r, us, rP, h, k, f]
    ⦃fun x s' => LocEq s' s₀ ∧
      AM.ok (foldPrefixFast f.toNat (decI r) (decI us) rP.toNat (decE h) k.toNat) a₀ ∧
      ArenaD s'.mem (AM.st (foldPrefixFast f.toNat (decI r) (decI us) rP.toNat (decE h) k.toNat) a₀) ∧
      AM.res (foldPrefixFast f.toNat (decI r) (decI us) rP.toNat (decE h) k.toNat) a₀ =
        decE (x.headD 0) ∧ HW (x.headD 0); ⊤⦄ := by
  apply M.triple_of_run
  intro s x s' hs hrun
  obtain ⟨hloc, hI⟩ := M.of_run (P := fun s => s = s₀) hs hrun
    (foldEntry_spec p hp (n + 1) s₀ r us rP h k f)
  subst hs
  obtain ⟨a', ha', hA', hw⟩ := foldEntryW_correct n _ _ a₀ hA r us rP h k f _ hh hr hus hI
  obtain ⟨hok, hst, hres⟩ := AM.of_run_ok _ _ _ _ ha'
  exact ⟨hloc, hok, hst ▸ hA', hres, hw⟩

end L.Arena
