module

public import ConLeche.Verify.Level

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
  sorry

theorem KeyEq.refl (a : Key) : KeyEq a a := ⟨rfl, fun _ => Iff.rfl⟩

theorem KeyEq.symm {a b : Key} (h : KeyEq a b) : KeyEq b a :=
  ⟨h.1.symm, fun z => (h.2 z).symm⟩

/-- The value of a piece depends on its key only up to `KeyEq`. -/
theorem pieceEval_congr {φ : Name → Nat} {a b : Key} (h : KeyEq a b) (k : Nat) :
    pieceEval φ a k = pieceEval φ b k := by
  sorry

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
  sorry

theorem insA_ok {L : List (Key × Nat)} (hL : NFOK L) {key : Key} {k : Nat}
    (hq : PieceOK (key, k)) : NFOK (insA L key k) := by
  sorry

theorem unionA_eval (φ : Name → Nat) (a b : List (Key × Nat)) :
    evalList φ (unionA a b) = max (evalList φ a) (evalList φ b) := by
  sorry

theorem unionA_ok {a b : List (Key × Nat)} (ha : NFOK a) (hb : NFOK b) : NFOK (unionA a b) := by
  sorry

/-! ## The successor -/

/-- Every offset `+ 1`. -/
def add1A (L : List (Key × Nat)) : List (Key × Nat) := L.map fun q => (q.1, q.2 + 1)

/-- `NF.shift m 1`: every offset `+ 1`, and the constant `1`. -/
def succA (L : List (Key × Nat)) : List (Key × Nat) := insA (add1A L) ([], none) 1

theorem succA_eval (φ : Name → Nat) (L : List (Key × Nat)) :
    evalList φ (succA L) = evalList φ L + 1 := by
  sorry

theorem succA_ok {L : List (Key × Nat)} (hL : NFOK L) : NFOK (succA L) := by
  sorry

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
  sorry

theorem mem_eraseA {z y : Name} {g : List Name} : z ∈ eraseA g y ↔ z ∈ g ∧ z ≠ y := by
  sorry

theorem extendA_eval (φ : Name → Nat) (c : List Name) (u acc : List (Key × Nat)) :
    evalList φ (extendA c u acc) =
      max (evalList φ acc) (if Holds φ c then evalList φ u else 0) := by
  sorry

theorem extendA_ok {c : List Name} {u acc : List (Key × Nat)} (hu : NFOK u) (ha : NFOK acc) :
    NFOK (extendA c u acc) := by
  sorry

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

theorem anyHolds_condsA (φ : Name → Nat) (v : List (Key × Nat)) (cs : List (List Name)) :
    AnyHolds φ (condsA v cs) ↔ AnyHolds φ cs ∨ evalList φ v ≠ 0 := by
  sorry

theorem imaxA_eval (φ : Name → Nat) (u v : List (Key × Nat)) :
    evalList φ (imaxA u v) =
      if evalList φ v = 0 then 0 else max (evalList φ u) (evalList φ v) := by
  sorry

theorem imaxA_ok {u v : List (Key × Nat)} (hu : NFOK u) (hv : NFOK v) : NFOK (imaxA u v) := by
  sorry

end L.Arena
