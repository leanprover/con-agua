module

public import ConAgua.Arena.IotaFrameRef
public import ConAgua.Arena.IotaFrameBase
import ConAgua.Arena.RecClassSpec.CloseLams
import ConRon.Bridge.Checker.PooledOleans

@[expose] public section

/-!
# The ι frame's `e_view` readings (lane ronsync8)

`e_view` at a `bvar`, the twin's `viewBVar`/`viewSort` runs, the `IW` top's bound.
-/

open ConRon.Arena
open Std.WP

namespace L.Ind

open L.Arena

theorem viewBVar_run' {a : AState} {h : EIdx} :
    (viewBVar h).run a = .ok (a.store.viewBVar h, a) := by
  simp [viewBVar, StateT.run_get]; rfl

theorem viewSort_run' {a : AState} {h : EIdx} :
    (viewSort h).run a = .ok (a.store.viewSort h, a) := by
  simp [viewSort, StateT.run_get]; rfl

/-- **`e_view` at a `bvar`**: the memory kept, the twin's `viewBVar` the index word. -/
theorem eView_bvar {p : Prog} (hp : p.lookup "e_view" = some eView) {n : Nat}
    {m m' : Mem} {a : AState} (hR : ArenaR m a) {h : Word} {r : List Word}
    (h0 : tagW h = 0) (hc : callW p n "e_view" [h] m = some (r, m')) :
    m' = m ∧ a.store.viewBVar (decE h) = some (r.tail.headD 0).toNat := by
  obtain ⟨rfl, v, hv, hvr, ht⟩ := eView_callW_view hp hR hc
  have h0' : r.headD 0 = 0 := by rw [ht, h0]
  cases v <;> simp only [ViewR, h0'] at hvr
  all_goals first
    | (exfalso; revert hvr; decide)
    | (exfalso; obtain ⟨h1, -⟩ := hvr; revert h1; decide)
    | skip
  rename_i k
  refine ⟨rfl, ?_⟩
  rw [ConRon.Bridge.viewBVar_of_view hv, ← hvr.2, L.getD_one]

theorem iwTop_lt' (m : Mem) : iwTop m < 2 ^ 64 := UInt64.toNat_lt _

end L.Ind
