module

public import ConAgua.Arena.LevelNormGo
public import ConAgua.Arena.LevelNormRel
public import ConAgua.Arena.LevelFlatRel
import ConAgua.Census.Attr
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# The normal form of a level is exact, and the canonical forms decide equality

* **The memo** (`MmR`): every node of the trie holds a level pointer and an `NFOK` normal form
  exact for its level (`EntOK`). `mmFindW_ok`: a hit is such an entry for the key; `mmPutW_ok`:
  the trie with one more such entry. Nothing about the trie's shape is needed: a miss only costs
  the recomputation.
* `normGoW_ok`: `norm_go(l, pre, hp, mm)` returns an `NFOK` normal form exact for `l` (`hp = 0`)
  or for `imax P l` (`hp ≠ 0`, `pre` the normal form `P`), and a memo that is still `MmR`:
  con-leche's `normGo_spec`, by induction on the L fuel.
* The canonical form (con-leche's `NF.minimize`, `norm_eq_iff`, on lists with set-guards, as
  con-ron's `Refine/LevelCanon.lean`): `minA L` keeps the pieces of `L` that no piece at another
  key dominates (`minA_mem`); two `NFOK` lists exact for levels equal at every assignment have the
  same minimised pieces up to `KeyEq` (`canon_abs`, Géran's separation argument through
  con-leche's `exists_pieceLe`). `minW_ok`, `allInW_ok`: `nf_min` and `nf_all_in` compute them.
-/

namespace L.Arena

open ConLeche ConLeche.Level

variable {N : Word → Name → Prop} {m m' : Mem}

/-! ## The memo -/

/-- A memo entry: the key is a level pointer, the value an `NFOK` normal form exact for it. -/
def EntOK (N : Word → Name → Prop) (m : Mem) (key v : Word) : Prop :=
  ∃ L A, LvR N m key L ∧ NfR N m v A ∧ NFOK A ∧ ∀ φ, evalList φ A = eval φ L

/-- **The memo**: a trie whose every node holds an entry. -/
inductive MmR (N : Word → Name → Prop) (m : Mem) : Word → Prop
  | nil : MmR N m 0
  | node {t key v kids l r : Word} : Cell m t key v kids → Cell m kids l r 0 →
      EntOK N m key v → MmR N m l → MmR N m r → MmR N m t

theorem EntOK.mono (he : HeapExt m m') {key v : Word} (h : EntOK N m key v) : EntOK N m' key v := by
  obtain ⟨L, A, hl, ha, ho, hv⟩ := h
  exact ⟨L, A, hl.mono he, ha.mono he, ho, hv⟩

theorem MmR.mono (he : HeapExt m m') {t : Word} (h : MmR N m t) : MmR N m' t := by
  induction h with
  | nil => exact .nil
  | node hc hk he' _ _ ih1 ih2 => exact .node (hc.mono he) (hk.mono he) (he'.mono he) ih1 ih2

/-- **`mm_find`**: a hit is an entry for the key. -/
@[refines_part ConLeche.Level.Memo "probe"]
theorem mmFindW_ok (n : Nat) : ∀ {t key h f : Word}, MmR N m t → mmFindW n m t key h = some f →
    f = 0 ∨ ∃ v kids, Cell m f key v kids ∧ EntOK N m key v := by
  sorry

/-- **`mm_put`**: the trie with one more entry. -/
@[refines_part ConLeche.Level.Memo "insert"]
theorem mmPutW_ok (n : Nat) : ∀ {m m' : Mem} {t key v h r : Word}, MmR N m t → EntOK N m key v →
    mmPutW n m t key v h = some (r, m') → HeapExt m m' ∧ MmR N m' r := by
  sorry

/-! ## `norm_go` -/

/-- What `norm_go(l, pre, hp, _)` computes: `l`, or `imax P l`. -/
def preEvalL (φ : Name → Nat) (hp : Word) (P : List (Key × Nat)) (L : Level) : Nat :=
  if hp = 0 then eval φ L else if eval φ L = 0 then 0 else max (evalList φ P) (eval φ L)

/-- **`norm_go` is `normGo`: an exact `NFOK` normal form, and a memo.** -/
@[refines ConLeche.Level.normGo]
theorem normGoW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {l pre hp mm x mm' : Word}
    {L : Level} {P : List (Key × Nat)}, LvR N m l L → MmR N m mm →
    (hp ≠ 0 → NfR N m pre P ∧ NFOK P) → normGoW n m l pre hp mm = some (x, mm', m') →
    HeapExt m m' ∧ MmR N m' mm' ∧ ∃ A, NfR N m' x A ∧ NFOK A ∧
      ∀ φ, evalList φ A = preEvalL φ hp P L := by
  sorry

/-! ## The canonical form -/

/-- No piece of `M` at another key dominates `q`. -/
def undomB (M : List (Key × Nat)) (q : Key × Nat) : Bool :=
  M.all fun q' => !(pieceLe q.1 q.2 q'.1 q'.2 && !keyEqB q'.1 q.1)

/-- `NF.minimize`: the undominated pieces. -/
def minA (L : List (Key × Nat)) : List (Key × Nat) := L.filter (undomB L)

/-- Every piece of `a` is, up to `KeyEq`, a piece of `b` with the same offset. -/
def allInA (a b : List (Key × Nat)) : Bool :=
  a.all fun p => b.any fun q => keyEqB q.1 p.1 && q.2 == p.2

/-- **The canonical forms decide equality**: for `NFOK` lists, the minimised lists agree as sets
up to `KeyEq` exactly when the lists agree everywhere. -/
theorem canon_eq_iff {La Lb : List (Key × Nat)} (hoa : NFOK La) (hob : NFOK Lb) :
    (allInA (minA La) (minA Lb) && allInA (minA Lb) (minA La)) = true ↔
      ∀ φ, evalList φ La = evalList φ Lb := by
  sorry

/-- **`nf_keyeq` decides `KeyEq`.** -/
@[refines_part ConLeche.Level.NF.undominated "key' != key"]
theorem keyEqW_ok (hN : NameRel N) (n : Nat) {t u z : Word} {T U : Key × Nat}
    (ht : HdR N m t T) (hu : HdR N m u U) (h : keyEqW n m t u = some z) :
    z = b2w (keyEqB U.1 T.1) := by
  sorry

/-- **`nf_undom` is `undomB`.** -/
@[refines ConLeche.Level.NF.undominated]
theorem undomW_ok (hN : NameRel N) (n : Nat) : ∀ {cur t z : Word} {C : List (Key × Nat)}
    {T : Key × Nat}, NfR N m cur C → HdR N m t T → undomW n m cur t = some z →
    z = b2w (undomB C T) := by
  sorry

/-- **`nf_min` is `minA`** (`nf_min(m, cur)` filters the suffix `cur` by `m`'s pieces). -/
@[refines ConLeche.Level.NF.minimize]
theorem minW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {mp cur r : Word}
    {M C : List (Key × Nat)}, NfR N m mp M → NfR N m cur C → minW n m mp cur = some (r, m') →
    HeapExt m m' ∧ NfR N m' r (C.filter (undomB M)) := by
  sorry

/-- **`nf_has`**: a piece of `b` at `t`'s key with its offset. -/
@[refines_part ConLeche.Level.NF.canon "has"]
theorem nfHasW_ok (hN : NameRel N) (n : Nat) : ∀ {b t z : Word} {B : List (Key × Nat)}
    {T : Key × Nat}, NfR N m b B → HdR N m t T → nfHasW n m b t = some z →
    z = b2w (B.any fun q => keyEqB q.1 T.1 && q.2 == T.2) := by
  sorry

/-- **`nf_all_in` is `allInA`.** -/
@[refines_part ConLeche.Level.NF.canon "all in"]
theorem allInW_ok (hN : NameRel N) (n : Nat) : ∀ {a b z : Word} {A B : List (Key × Nat)},
    NfR N m a A → NfR N m b B → allInW n m a b = some z → z = b2w (allInA A B) := by
  sorry

end L.Arena
