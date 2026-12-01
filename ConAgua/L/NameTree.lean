module

public import ConAgua.L.Tab

@[expose] public section

/-!
# Name codes and name trees of a program

`nameCode` is injective (`nameCode_inj`); `progTree p` is the tree of `p`'s function names keyed by
their codes (`progTree_spec`), and `Prog.nrt` gives every function's result count
(`Prog.nrTree_spec`, `nrOf_nrt`). With `forall_of_all` and friends these are what the per-function
kernel checks (`L/Lits.lean`, `L/WriteSetSplit.lean`, the compiler's `prog_wf`) are built from.
-/

namespace L

/-! ## Names as numbers (`nameCode`, `L/Tab.lean`) -/

theorem bytesCode_inj : ∀ {a b : List UInt8}, bytesCode a = bytesCode b → a = b
  | [], [], _ => rfl
  | [], b :: l, h => by simp only [bytesCode] at h; omega
  | b :: l, [], h => by simp only [bytesCode] at h; omega
  | b :: l, b' :: l', h => by
    simp only [bytesCode] at h
    have hb := b.toNat_lt; have hb' := b'.toNat_lt
    have h1 : b.toNat = b'.toNat := by omega
    have h2 : bytesCode l = bytesCode l' := by omega
    rw [UInt8.toNat_inj.mp h1, bytesCode_inj h2]

theorem nameCode_inj {a b : String} (h : nameCode a = nameCode b) : a = b := by
  have h := bytesCode_inj h
  apply String.toByteArray_inj.mp
  cases ha : a.toByteArray; cases hb : b.toByteArray
  rw [ha, hb] at h
  simp_all [Array.toList_inj]

/-! ## A search tree of names (`NTree`, `L/Tab.lean`) -/


/-- The tree of a program's names, built right to left (so the tree's maps are `p.lookup`'s);
`none` if a name occurs twice. -/
def progTree : Prog → Option NTree
  | [] => some .leaf
  | (f, fd) :: p => (progTree p).bind (·.insert (nameCode f) fd.nparams)

theorem progTree_spec : ∀ {p : Prog} {t : NTree}, progTree p = some t →
    (p.map (·.1)).Nodup ∧ ∀ f, t.find (nameCode f) = (p.lookup f).map (·.nparams)
  | [], t, h => by
    simp only [progTree, Option.some.injEq] at h; subst h
    exact ⟨List.nodup_nil, fun _ => rfl⟩
  | (f, fd) :: p, t, h => by
    simp only [progTree, Option.bind_eq_some_iff] at h
    obtain ⟨t₀, h0, hi⟩ := h
    obtain ⟨hnd, hf⟩ := progTree_spec h0
    obtain ⟨hn, hf'⟩ := NTree.find_insert hi
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun g => ?_⟩
    · have := hf f
      rw [hn, eq_comm, Option.map_eq_none_iff, List.lookup_eq_none_iff] at this
      obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
      simpa [hxe] using this x hx
    · rw [hf', hf, List.lookup_cons]
      by_cases hg : g = f
      · simp [hg]
      · have : nameCode g ≠ nameCode f := fun h => hg (nameCode_inj h)
        have hb : (g == f) = false := by simpa using hg
        simp [hb, this]


/-- With distinct names, `Prog.nrt` maps every function to its result count (`Compile.lean`). -/
theorem Prog.nrTree_spec : ∀ {p : Prog}, (p.map (·.1)).Nodup →
    ∃ t, Prog.nrTree p = some t ∧ ∀ f, t.find (nameCode f) = (p.lookup f).map (Stmt.nret ·.body)
  | [], _ => ⟨.leaf, rfl, fun _ => rfl⟩
  | (f, fd) :: p, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨t₀, h0, hf⟩ := Prog.nrTree_spec hnd.2
    have hn : t₀.find (nameCode f) = none := by
      rw [hf, Option.map_eq_none_iff, List.lookup_eq_none_iff]
      intro x hx
      have : f ≠ x.1 := fun he => hnd.1 (List.mem_map.mpr ⟨x, hx, he.symm⟩)
      simpa using this
    obtain ⟨t₁, h1⟩ := Option.isSome_iff_exists.mp (NTree.insert_isSome (v := Stmt.nret fd.body) hn)
    obtain ⟨_, hf'⟩ := NTree.find_insert h1
    refine ⟨t₁, by simp [Prog.nrTree, h0, h1], fun g => ?_⟩
    rw [hf', hf, List.lookup_cons]
    by_cases hg : g = f
    · simp [hg]
    · have : nameCode g ≠ nameCode f := fun h => hg (nameCode_inj h)
      have hb : (g == f) = false := by simpa using hg
      simp [hb, this]

/-- `nrOf (Prog.nrt p)` gives every function's result count, if the names are distinct. -/
theorem nrOf_nrt {p : Prog} (hnd : (p.map (·.1)).Nodup) (tab : Tab) {f : FnName} {fd : FunDecl}
    (h : p.lookup f = some fd) : nrOf (Prog.nrt p) tab f = Stmt.nret fd.body := by
  obtain ⟨t, ht, hf⟩ := Prog.nrTree_spec hnd
  simp [nrOf, Prog.nrt, ht, hf, h]

theorem forall_mem_cons_of {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a)
    (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hl x hx

theorem forall_of_all {α : Type} (f : α → Bool) (l : List α) (h : l.all f = true) :
    ∀ x ∈ l, f x = true := by
  simpa [List.all_eq_true] using h

theorem forall_mem_nil_of {α : Type} (P : α → Prop) : ∀ x ∈ ([] : List α), P x := by simp

end L
