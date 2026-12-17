module

public import ConLeche.Verify.Level
-- `import all`: the proofs unfold `pieceEval`, `evalList`, `Holds` and `listLe`, which
-- `ConLeche.Verify.Level` does not expose.
import all ConLeche.Verify.Level

@[expose] public section

/-!
# The normal form as L builds it: lists of pieces with set-guards

The abstract side of `LevelNorm.lean`/`LevelNormGo.lean`'s refinements. con-leche's normal form
is a `Std.HashMap Key Nat` with guards sorted by `nameLt`; L's (con-leche #678's porting ruling,
as con-ron's port) is an association list of pieces whose guards are SETS of names. Its meaning
is con-leche's own semantics of a list of pieces (`pieceEval`, `evalList`, `pieceLe`, `listLe`,
the separation theorem `exists_pieceLe`), which reads a guard by membership only.

* `KeyEq`: two keys are the same key (the same parameter, the same set of guard names); `keyEqB`
  decides it. `NFOK`: the invariant of every normal form L builds (no constant piece `0`; a
  parameter piece's parameter not in its guard; keys pairwise distinct up to `KeyEq`), con-ron's.
* The operations, as L computes them on the decoded lists: `insA` (`NF.insertMax`, merge on
  insert), `unionA`, `add1A`/`succA` (`NF.shift m 1`), `gUnionA`/`eraseA`/`extKeyA` (set-guards),
  `extendA`, `addGuardA`/`condA`/`condsA` (`condOf`, `NF.conds`), `imaxA`.
* Each is exact (`…_eval`) and keeps `NFOK` (`…_ok`).
-/

namespace L.Arena

open ConLeche ConLeche.Level

/-! ## Keys and the invariant -/

/-- Two keys are the same key: the same parameter and the same set of guard names. -/
def KeyEq (a b : Key) : Prop := a.2 = b.2 ∧ ∀ z, z ∈ a.1 ↔ z ∈ b.1

/-- `KeyEq`, decided as L decides it. -/
def keyEqB (a b : Key) : Bool := a.2 == b.2 && subsetNames a.1 b.1 && subsetNames b.1 a.1

theorem keyEqB_iff {a b : Key} : keyEqB a b = true ↔ KeyEq a b := by
  simp only [keyEqB, KeyEq, Bool.and_eq_true, beq_iff_eq, subsetNames_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun z => ⟨h2 z, h3 z⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun z => (h2 z).1⟩, fun z => (h2 z).2⟩

theorem KeyEq.refl (a : Key) : KeyEq a a := ⟨rfl, fun _ => Iff.rfl⟩

theorem KeyEq.symm {a b : Key} (h : KeyEq a b) : KeyEq b a :=
  ⟨h.1.symm, fun z => (h.2 z).symm⟩

/-- The value of a piece depends on its key only up to `KeyEq`. -/
theorem pieceEval_congr {φ : Name → Nat} {a b : Key} (h : KeyEq a b) (k : Nat) :
    pieceEval φ a k = pieceEval φ b k := by
  obtain ⟨g, x⟩ := a
  obtain ⟨h', y⟩ := b
  obtain ⟨hxy, hgh⟩ := h
  simp only at hxy hgh
  subst hxy
  have : Holds φ g ↔ Holds φ h' := by
    simp only [Holds]
    exact ⟨fun H z hz => H z ((hgh z).mpr hz), fun H z hz => H z ((hgh z).mp hz)⟩
  cases x <;> simp only [pieceEval, this]

/-- A piece L may hold: a constant is not `0`, a parameter is not in its own guard. -/
def PieceOK (q : Key × Nat) : Prop :=
  (q.1.2 = none → q.2 ≠ 0) ∧ ∀ x, q.1.2 = some x → x ∉ q.1.1

/-- The invariant of every normal form L builds. -/
structure NFOK (L : List (Key × Nat)) : Prop where
  /-- No constant piece has the offset `0`. -/
  nozero : ∀ q ∈ L, q.1.2 = none → q.2 ≠ 0
  /-- A parameter piece's parameter is not in its guard. -/
  keyok : ∀ q ∈ L, ∀ x, q.1.2 = some x → x ∉ q.1.1
  /-- No two pieces have the same key. -/
  distinct : L.Pairwise fun p q => ¬ KeyEq p.1 q.1

theorem NFOK.nil : NFOK [] := ⟨by simp, by simp, List.Pairwise.nil⟩

theorem nfok_cons {q : Key × Nat} {L : List (Key × Nat)} :
    NFOK (q :: L) ↔ PieceOK q ∧ (∀ a ∈ L, ¬ KeyEq q.1 a.1) ∧ NFOK L := by
  constructor
  · intro h
    refine ⟨⟨h.nozero q (.head _), h.keyok q (.head _)⟩, (List.pairwise_cons.mp h.distinct).1,
      ⟨fun a ha => h.nozero a (.tail _ ha), fun a ha => h.keyok a (.tail _ ha),
        (List.pairwise_cons.mp h.distinct).2⟩⟩
  · rintro ⟨hq, hd, hL⟩
    refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨hd, hL.distinct⟩⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hq.1
      · exact hL.nozero a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hq.2
      · exact hL.keyok a ha

theorem pieceEval_mono {φ : Name → Nat} (key : Key) {k k' : Nat} (h : k ≤ k') :
    pieceEval φ key k ≤ pieceEval φ key k' := by
  obtain ⟨g, _ | x⟩ := key <;> simp only [pieceEval] <;> split <;> omega

/-! ## Insertion and union -/

/-- `NF.insertMax`: at a piece with the same key the larger offset (the old piece's guard kept),
else the new piece at the end. -/
def insA : List (Key × Nat) → Key → Nat → List (Key × Nat)
  | [], key, k => [(key, k)]
  | q :: L, key, k =>
    if keyEqB q.1 key then (if k ≤ q.2 then q :: L else (q.1, k) :: L) else q :: insA L key k

/-- `NF.union`: the pieces of `b` inserted into `a`, in order. -/
def unionA (a b : List (Key × Nat)) : List (Key × Nat) :=
  b.foldl (fun acc q => insA acc q.1 q.2) a

theorem insA_eval (φ : Name → Nat) (L : List (Key × Nat)) (key : Key) (k : Nat) :
    evalList φ (insA L key k) = max (evalList φ L) (pieceEval φ key k) := by
  induction L with
  | nil => simp [insA, evalList]
  | cons q L ih =>
    simp only [insA]
    split
    · next he =>
      have hk := pieceEval_congr (φ := φ) (keyEqB_iff.mp he)
      split
      · next hle =>
        have := pieceEval_mono (φ := φ) q.1 hle
        simp only [evalList]; rw [← hk]; omega
      · next hle =>
        have := pieceEval_mono (φ := φ) q.1 (Nat.le_of_lt (Nat.lt_of_not_le hle))
        simp only [evalList]; rw [← hk]; omega
    · simp only [evalList, ih]; omega

theorem insA_keys {key : Key} {k : Nat} {a : Key × Nat} :
    ∀ {L : List (Key × Nat)}, a ∈ insA L key k → (∃ b ∈ L, a.1 = b.1) ∨ a.1 = key
  | [], h => by simp [insA] at h; exact .inr (by rw [h])
  | q :: L, h => by
    simp only [insA] at h
    split at h
    · split at h
      · exact .inl ⟨a, h, rfl⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl ⟨q, .head _, rfl⟩
        · exact .inl ⟨a, .tail _ h, rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inl ⟨a, .head _, rfl⟩
      · rcases insA_keys h with ⟨b, hb, e⟩ | e
        · exact .inl ⟨b, .tail _ hb, e⟩
        · exact .inr e

theorem insA_ok {L : List (Key × Nat)} (hL : NFOK L) {key : Key} {k : Nat}
    (hq : PieceOK (key, k)) : NFOK (insA L key k) := by
  induction L with
  | nil => exact nfok_cons.mpr ⟨hq, by simp, .nil⟩
  | cons q L ih =>
    obtain ⟨hq', hd, hL'⟩ := nfok_cons.mp hL
    simp only [insA]
    split
    · split
      · exact hL
      · next hle =>
        exact nfok_cons.mpr ⟨⟨fun _ => by omega, hq'.2⟩, hd, hL'⟩
    · next hne =>
      refine nfok_cons.mpr ⟨hq', fun a ha => ?_, ih hL'⟩
      rcases insA_keys ha with ⟨b, hb, e⟩ | e
      · rw [e]; exact hd b hb
      · rw [e]; intro h; exact hne (keyEqB_iff.mpr h)

theorem unionA_eval (φ : Name → Nat) (a b : List (Key × Nat)) :
    evalList φ (unionA a b) = max (evalList φ a) (evalList φ b) := by
  induction b generalizing a with
  | nil => simp [unionA, evalList]
  | cons q b ih =>
    simp only [unionA, List.foldl_cons] at ih ⊢
    rw [ih, insA_eval]; simp only [evalList]; omega

theorem unionA_ok {a b : List (Key × Nat)} (ha : NFOK a) (hb : NFOK b) : NFOK (unionA a b) := by
  induction b generalizing a with
  | nil => exact ha
  | cons q b ih =>
    obtain ⟨hq, -, hb'⟩ := nfok_cons.mp hb
    simp only [unionA, List.foldl_cons] at ih ⊢
    exact ih (insA_ok ha hq) hb'

/-! ## The successor -/

/-- Every offset `+ 1`. -/
def add1A (L : List (Key × Nat)) : List (Key × Nat) := L.map fun q => (q.1, q.2 + 1)

/-- `NF.shift m 1`: every offset `+ 1`, and the constant `1`. -/
def succA (L : List (Key × Nat)) : List (Key × Nat) := insA (add1A L) ([], none) 1

theorem piece_succ (φ : Name → Nat) (key : Key) (k : Nat) :
    max (pieceEval φ key (k + 1)) 1 = pieceEval φ key k + 1 := by
  obtain ⟨g, _ | x⟩ := key <;> simp only [pieceEval] <;> split <;> omega

theorem add1A_eval (φ : Name → Nat) :
    ∀ L : List (Key × Nat), max (evalList φ (add1A L)) 1 = evalList φ L + 1
  | [] => by simp [add1A, evalList]
  | q :: L => by
    have h1 := piece_succ φ q.1 q.2
    have h2 := add1A_eval φ L
    simp only [add1A, List.map_cons, evalList] at h2 ⊢
    omega

theorem add1A_ok : ∀ {L : List (Key × Nat)}, NFOK L → NFOK (add1A L)
  | [], _ => .nil
  | q :: L, h => by
    obtain ⟨hq, hd, hL⟩ := nfok_cons.mp h
    refine nfok_cons.mpr ⟨⟨fun _ => by simp, hq.2⟩, fun a ha => ?_, add1A_ok hL⟩
    simp only [List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact hd b hb

theorem succA_eval (φ : Name → Nat) (L : List (Key × Nat)) :
    evalList φ (succA L) = evalList φ L + 1 := by
  rw [succA, insA_eval, ← add1A_eval φ L]
  simp [pieceEval, Holds]

theorem succA_ok {L : List (Key × Nat)} (hL : NFOK L) : NFOK (succA L) := by
  exact insA_ok (add1A_ok hL) ⟨fun _ => by simp, by simp⟩

/-! ## Guards as sets, and `extend` -/

/-- The names of `g` that `acc` lacks, consed onto `acc` (`guardUnion` on sets). -/
def gUnionA (acc g : List Name) : List Name :=
  g.foldl (fun acc x => if acc.contains x then acc else x :: acc) acc

/-- Every occurrence of `y` dropped. -/
def eraseA (g : List Name) (y : Name) : List Name := g.filter fun z => !(z == y)

/-- `extKey`: the condition `c` added to a key's guard, its own parameter taken out. -/
def extKeyA (c : List Name) : Key → Key
  | (g, none) => (gUnionA c g, none)
  | (g, some y) => (eraseA (gUnionA c g) y, some y)

/-- `NF.extend`: the pieces of `u`, each under the condition `c` too, inserted into `acc`. -/
def extendA (c : List Name) (u acc : List (Key × Nat)) : List (Key × Nat) :=
  u.foldl (fun acc q => insA acc (extKeyA c q.1) q.2) acc

theorem mem_gUnionA {z : Name} {acc g : List Name} : z ∈ gUnionA acc g ↔ z ∈ acc ∨ z ∈ g := by
  induction g generalizing acc with
  | nil => simp [gUnionA]
  | cons x g ih =>
    simp only [gUnionA, List.foldl_cons] at ih ⊢
    rw [ih]
    by_cases h : x ∈ acc
    · simp only [List.contains_iff_mem, h, ↓reduceIte, List.mem_cons]
      grind
    · simp only [List.contains_iff_mem, h, ↓reduceIte, List.mem_cons]
      grind

theorem mem_eraseA {z y : Name} {g : List Name} : z ∈ eraseA g y ↔ z ∈ g ∧ z ≠ y := by
  simp [eraseA]

theorem holds_gUnionA {φ : Name → Nat} {a b : List Name} :
    Holds φ (gUnionA a b) ↔ Holds φ a ∧ Holds φ b := by
  simp only [Holds, mem_gUnionA]
  exact ⟨fun h => ⟨fun z hz => h z (.inl hz), fun z hz => h z (.inr hz)⟩,
    fun ⟨h1, h2⟩ z hz => hz.elim (h1 z) (h2 z)⟩

theorem holds_eraseA {φ : Name → Nat} {y : Name} {g : List Name} :
    (φ y ≠ 0 ∧ Holds φ (eraseA g y)) ↔ (φ y ≠ 0 ∧ Holds φ g) := by
  simp only [Holds, mem_eraseA]
  constructor
  · intro ⟨hy, h⟩
    refine ⟨hy, fun z hz => ?_⟩
    by_cases hzy : z = y
    · subst hzy; exact hy
    · exact h z ⟨hz, hzy⟩
  · intro ⟨hy, h⟩
    exact ⟨hy, fun z hz => h z hz.1⟩

theorem pieceEval_extKeyA (φ : Name → Nat) (c : List Name) (key : Key) (k : Nat) :
    pieceEval φ (extKeyA c key) k = if Holds φ c then pieceEval φ key k else 0 := by
  obtain ⟨g, _ | y⟩ := key
  · simp only [extKeyA, pieceEval]
    have h := holds_gUnionA (φ := φ) (a := c) (b := g)
    split <;> split <;> (try split) <;> grind
  · simp only [extKeyA, pieceEval]
    have h := holds_eraseA (φ := φ) (y := y) (g := gUnionA c g)
    rw [holds_gUnionA] at h
    split <;> split <;> (try split) <;> grind

theorem extendA_eval (φ : Name → Nat) (c : List Name) (u acc : List (Key × Nat)) :
    evalList φ (extendA c u acc) =
      max (evalList φ acc) (if Holds φ c then evalList φ u else 0) := by
  induction u generalizing acc with
  | nil => simp [extendA, evalList]
  | cons q u ih =>
    simp only [extendA, List.foldl_cons] at ih ⊢
    rw [ih, insA_eval, pieceEval_extKeyA]
    by_cases hc : Holds φ c <;> simp only [hc, ↓reduceIte, evalList] <;> omega

theorem extendA_ok {c : List Name} {u acc : List (Key × Nat)} (hu : NFOK u) (ha : NFOK acc) :
    NFOK (extendA c u acc) := by
  induction u generalizing acc with
  | nil => exact ha
  | cons q u ih =>
    obtain ⟨hq, -, hu'⟩ := nfok_cons.mp hu
    simp only [extendA, List.foldl_cons] at ih ⊢
    refine ih hu' (insA_ok ha ?_)
    obtain ⟨⟨g, _ | y⟩, k⟩ := q
    · exact ⟨fun _ => hq.1 rfl, by simp [extKeyA]⟩
    · refine ⟨by simp [extKeyA], ?_⟩
      simp only [extKeyA, Option.some.injEq]
      rintro x rfl
      simp [mem_eraseA]

/-! ## Conditions and `imax` -/

/-- `x` added to a guard unless already there (`guardUnion [x] g` on sets). -/
def addGuardA (x : Name) (g : List Name) : List Name := if g.contains x then g else x :: g

/-- `condOf`: the condition under which a piece is nonzero (none for a constant `0`). -/
def condA : Key → Nat → Option (List Name)
  | (g, none), k => if k = 0 then none else some g
  | (g, some x), _ => some (addGuardA x g)

/-- `NF.conds` from `cs`: the condition of every piece of `v`, by `addCond`. -/
def condsA (v : List (Key × Nat)) (cs : List (List Name)) : List (List Name) :=
  v.foldl (fun cs q => match condA q.1 q.2 with | some c => addCond c cs | none => cs) cs

/-- `NF.imax`: `v`, and `u` under each condition of `v`. -/
def imaxA (u v : List (Key × Nat)) : List (Key × Nat) :=
  (condsA v []).foldl (fun acc c => extendA c u acc) v

theorem condA_holds (φ : Name → Nat) (key : Key) (k : Nat) :
    (∃ c, condA key k = some c ∧ Holds φ c) ↔ pieceEval φ key k ≠ 0 := by
  obtain ⟨g, _ | x⟩ := key
  · simp only [condA, pieceEval]
    by_cases hk : k = 0
    · subst hk; simp
    · by_cases hg : Holds φ g
      · simp only [hk, hg, ↓reduceIte]; exact ⟨fun _ => hk, fun _ => ⟨g, rfl, hg⟩⟩
      · simp only [hk, hg, ↓reduceIte]
        exact ⟨fun ⟨c, hc, h⟩ => absurd (Option.some.inj hc ▸ h) hg, fun h => absurd rfl h⟩
  · simp only [condA, pieceEval, Option.some.injEq, exists_eq_left']
    have : Holds φ (addGuardA x g) ↔ φ x ≠ 0 ∧ Holds φ g := by
      unfold addGuardA
      split
      · next h =>
        have h : x ∈ g := by simpa using h
        exact ⟨fun H => ⟨H x h, H⟩, fun H => H.2⟩
      · simp [Holds]
    rw [this]
    split
    · next h => exact ⟨fun _ => by omega, fun _ => h⟩
    · next h => exact ⟨fun h' => absurd h' h, fun h' => absurd rfl h'⟩

theorem anyHolds_condsA (φ : Name → Nat) (v : List (Key × Nat)) (cs : List (List Name)) :
    AnyHolds φ (condsA v cs) ↔ AnyHolds φ cs ∨ evalList φ v ≠ 0 := by
  induction v generalizing cs with
  | nil => simp [condsA, evalList]
  | cons q v ih =>
    simp only [condsA, List.foldl_cons] at ih ⊢
    rw [ih]
    have hq := condA_holds φ q.1 q.2
    have e : evalList φ (q :: v) ≠ 0 ↔ pieceEval φ q.1 q.2 ≠ 0 ∨ evalList φ v ≠ 0 := by
      simp only [evalList]; omega
    rw [e, ← hq]
    cases hc : condA q.1 q.2 with
    | none => simp only [reduceCtorEq, false_and, exists_false, false_or]
    | some c =>
      simp only [anyHolds_addCond, Option.some.injEq, exists_eq_left']
      grind

theorem foldl_extendA_eval (φ : Name → Nat) (u : List (Key × Nat)) :
    ∀ (cs : List (List Name)) (acc : List (Key × Nat)),
      evalList φ (cs.foldl (fun acc c => extendA c u acc) acc)
        = max (evalList φ acc) (if AnyHolds φ cs then evalList φ u else 0)
  | [], acc => by simp [AnyHolds]
  | c :: cs, acc => by
    simp only [List.foldl_cons, foldl_extendA_eval φ u cs, extendA_eval, AnyHolds,
      List.mem_cons, exists_eq_or_imp]
    by_cases h1 : Holds φ c <;> by_cases h2 : ∃ a ∈ cs, Holds φ a <;> simp [h1, h2] <;> omega

theorem foldl_extendA_ok {u : List (Key × Nat)} (hu : NFOK u) :
    ∀ (cs : List (List Name)) {acc : List (Key × Nat)}, NFOK acc →
      NFOK (cs.foldl (fun acc c => extendA c u acc) acc)
  | [], _, h => h
  | _ :: cs, _, h => foldl_extendA_ok hu cs (extendA_ok hu h)

theorem imaxA_eval (φ : Name → Nat) (u v : List (Key × Nat)) :
    evalList φ (imaxA u v) =
      if evalList φ v = 0 then 0 else max (evalList φ u) (evalList φ v) := by
  rw [imaxA, foldl_extendA_eval]
  have := anyHolds_condsA φ v []
  have h0 : ¬ AnyHolds φ [] := by simp [AnyHolds]
  by_cases h : evalList φ v = 0
  · simp only [h, ↓reduceIte]; split <;> simp_all
  · have : AnyHolds φ (condsA v []) := this.mpr (.inr h)
    simp only [h, this, ↓reduceIte]
    omega

theorem imaxA_ok {u v : List (Key × Nat)} (hu : NFOK u) (hv : NFOK v) : NFOK (imaxA u v) := by
  exact foldl_extendA_ok hu _ hv

end L.Arena
