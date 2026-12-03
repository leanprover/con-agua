module

public import ConRon.Arena.Monad

@[expose] public section

/-!
# con-ron's checked word sum below a word

con-ron task #198 made eight sums of stream-derived counts and bound variable indices
`ConRon.Arena.addWord`, a `.native` decline past `2 ^ 64`. L aborts on the same overflow (and its
frontend reads no number of more than 18 digits, deviation D2), so on every run L completes the
sum is below a word, and there `addWord` is the plain sum.
-/

namespace L.Arena

open ConRon.Arena

/-- `addWord` below a word is the plain sum. -/
theorem addWord_of_lt {a b : Nat} (h : a + b < 2 ^ 64) : addWord a b = pure (a + b) := by
  unfold addWord; simp [Nat.not_le.mpr h]

/-- A run of `addWord` that succeeds is the plain sum and changes nothing. -/
theorem addWord_ok {a b r : Nat} {s s' : AState} (h : addWord a b s = .ok (r, s')) :
    s' = s ∧ r = a + b := by
  unfold addWord at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

end L.Arena
