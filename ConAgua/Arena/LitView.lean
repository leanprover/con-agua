module

public import ConAgua.Arena.View
public import ConAgua.Arena.ViewL

@[expose] public section

/-!
# A literal handle's view, by the kind word of its record

The three literal kinds share the `lit` table (`LitRefine.lean`): a node's word `0` is the kind,
`0` for `natVal`, `1` for `strVal`, `2` for `byteArrayVal`. `lit_view_rec`: a checked `lit`
handle views as the literal its record holds (`RecRel`); `lit_view_kind`: the kind word picks the
constructor.
-/

open ConRon.Arena

namespace L.Arena

/-- **A checked `lit` handle views as its record's literal.** -/
theorem lit_view_rec (m : Mem) (a : AState) (hR : ArenaR m a) (h : Word) (hh : h.toNat < 2 ^ 32)
    (hv : viewOK m h LIT) (hg : tagW h = 8) :
    ∃ l, a.store.view (decE h) = some (.lit l) ∧ RecRel m (tierW h) (idxW h) ⟨l⟩ := by
  obtain ⟨⟨l⟩, hk, hkr⟩ := node_of m a h litCS RecRel (·.lits) _ hR.lit.2 hv.2
  refine ⟨l, ?_, hkr⟩
  rw [view_tier m a hR h hh hv.1, get_lit _ h hh hg, Tbl.node?, hk]
  rfl

/-- **The kind word picks the literal's constructor.** -/
theorem lit_view_kind (m : Mem) (a : AState) (hR : ArenaR m a) (h : Word) (hh : h.toNat < 2 ^ 32)
    (hv : viewOK m h LIT) (hg : tagW h = 8) :
    (tfld m LIT (tierW h) (idxW h) 0 = 0 →
      ∃ N, a.store.view (decE h) = some (.lit (.natVal N)) ∧ NatRec m (tierW h) (idxW h) N) ∧
    (tfld m LIT (tierW h) (idxW h) 0 = 1 →
      ∃ s, a.store.view (decE h) = some (.lit (.strVal s)) ∧ StrRec m (tierW h) (idxW h) s) ∧
    (tfld m LIT (tierW h) (idxW h) 0 = 2 →
      ∃ b, a.store.view (decE h) = some (.lit (.byteArrayVal b)) ∧ ByteRec m (tierW h) (idxW h) b) ∧
    (tfld m LIT (tierW h) (idxW h) 0 = 0 ∨ tfld m LIT (tierW h) (idxW h) 0 = 1 ∨
      tfld m LIT (tierW h) (idxW h) 0 = 2) := by
  obtain ⟨l, hl, hr⟩ := lit_view_rec m a hR h hh hv hg
  cases l with
  | natVal N =>
    have h0 : tfld m LIT (tierW h) (idxW h) 0 = 0 := hr.1
    refine ⟨fun _ => ⟨N, hl, hr⟩, fun e => absurd (h0.symm.trans e) (by decide),
      fun e => absurd (h0.symm.trans e) (by decide), .inl h0⟩
  | strVal s =>
    have h0 : tfld m LIT (tierW h) (idxW h) 0 = 1 := hr.1
    refine ⟨fun e => absurd (h0.symm.trans e) (by decide), fun _ => ⟨s, hl, hr⟩,
      fun e => absurd (h0.symm.trans e) (by decide), .inr (.inl h0)⟩
  | byteArrayVal b =>
    have h0 : tfld m LIT (tierW h) (idxW h) 0 = 2 := hr.1
    refine ⟨fun e => absurd (h0.symm.trans e) (by decide), fun e => absurd (h0.symm.trans e) (by decide),
      fun _ => ⟨b, hl, hr⟩, .inr (.inr h0)⟩

end L.Arena
