module

public import ConRon.Arena.Intern
public import ConRon.Bridge.Pers

@[expose] public section

/-!
# Interning keeps the scratch tier's flag (lane `loopt3`)

`KeepsScr x`: every accepting run of `x` leaves `EStore.scratchOn` as it found it (a field only the
step bracket's `enterScratch`/`dropScratch` set), with its combinators and the name store's intern
(`internNNode_ks`). Pure twin reasoning.
-/

open ConRon.Arena


namespace L.Arena

/-- `x` keeps the scratch tier's flag on every accepting run. -/
def KeepsScr {α : Type} (x : AM α) : Prop :=
  ∀ s r s', x s = .ok (r, s') → s'.store.scratchOn = s.store.scratchOn

namespace KeepsScr

theorem pure' {α : Type} (a : α) : KeepsScr (pure a : AM α) := by
  intro s r s' h; exact congrArg (·.store.scratchOn) (ConRon.Bridge.AM.pure_ok h).2

theorem bind' {α β : Type} {x : AM α} {f : α → AM β} (hx : KeepsScr x)
    (hf : ∀ a, KeepsScr (f a)) : KeepsScr (x >>= f) := by
  intro s r s' h
  obtain ⟨a, s1, h1, h2⟩ := ConRon.Bridge.AM.bind_ok h
  exact (hf a _ _ _ h2).trans (hx _ _ _ h1)

theorem ite' {α : Type} {c : Prop} [Decidable c] {x y : AM α} (hx : KeepsScr x)
    (hy : KeepsScr y) : KeepsScr (if c then x else y) := by
  split <;> assumption

theorem fail' {α : Type} (e : CheckError) : KeepsScr (fail e : AM α) :=
  fun _ _ _ h => (ConRon.Bridge.AM.fail_ok h).elim

theorem get' : KeepsScr (get : AM AState) := by
  intro s r s' h; rw [(ConRon.Bridge.AM.get_ok h).2]

/-- A block that reads the state first: its continuation at that very state. -/
theorem getBind {β : Type} {f : AState → AM β}
    (hf : ∀ s r s', f s s = .ok (r, s') → s'.store.scratchOn = s.store.scratchOn) :
    KeepsScr (get >>= f) := by
  intro s r s' h
  obtain ⟨a, s1, h1, h2⟩ := ConRon.Bridge.AM.bind_ok h
  obtain ⟨rfl, rfl⟩ := ConRon.Bridge.AM.get_ok h1
  exact hf _ _ _ h2

end KeepsScr

open KeepsScr

theorem internNNode_ks (v : NNodeView) : KeepsScr (internNNode v) := by
  unfold internNNode
  refine getBind fun s r s' h => ?_
  dsimp only at h
  cases hf : s.store.ns.find? v with
  | some k => rw [hf] at h; exact (pure' _) _ _ _ h
  | none =>
    rw [hf] at h
    dsimp only at h
    by_cases hc : (if s.store.ns.scratchOn = true then s.store.ns.scr.sizeOf v
        else s.store.ns.pers.sizeOf v) < Idx.idxCap
    · rw [ite_eq_left hc] at h
      generalize hx : s.store.internName v = x at h
      obtain ⟨st', h'⟩ := x
      obtain ⟨_, t1, h1, h2⟩ := ConRon.Bridge.AM.bind_ok h
      rw [(ConRon.Bridge.AM.pure_ok h2).2, ConRon.Bridge.AM.set_ok h1]
      have : st' = (s.store.internName v).1 := by rw [hx]
      rw [this]; rfl
    · rw [ite_eq_right hc] at h
      exact (ConRon.Bridge.AM.fail_ok h).elim

end L.Arena
