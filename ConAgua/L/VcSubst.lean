module

public meta import Lean

public section

/-!
# `vc_subst`: a toolchain workaround, the verification conditions of `vcgen` in substituted form

**A toolchain workaround (v4.36.0, still needed on v4.37.0); recheck it at every toolchain move:
without it, ronsync22 measured 25 errors in `ConsLibSpecGrow` alone.** Lean v4.36.0's `vcgen`
predates the substitution of a precondition `s = s₀` and the splitting of a callee's post
`s' = s ∧ r = …` that later nightlies do (con-agua's proofs were written on nightly-2026-10-20,
which does both). On v4.36.0 they stay hypotheses of the verification condition (`h : s = s₀`,
`h : s✝¹ = s✝.setLocs [1] rs ∧ …`), and a proof written for the substituted form
(`simp only [St.setLoc_loc, …]; trivial`, `rename_i`, a `grind` that needs `(s.setLoc x v).mem`
as a term) fails. `vc_subst` restores that form, on `vcgen`'s own hypotheses only (the
inaccessible ones, `a✝`; a named hypothesis of the theorem, `h : Inv s₀`, stays): it splits every
such hypothesis that is a conjunction (recursively), then substitutes the variables `vcgen` introduced by their equations (`substOK`:
`s = s₀`, `s` goes; the theorem's own names stay), and closes the goal by `rfl` (a post's `Sig.normal = Sig.normal`, which the newer `vcgen` closes
itself) or by `contradiction` (both at reducible transparency: cheap on big states) where a
split hypothesis is one (`Sig.brk = Sig.normal`). It keeps the goal's case tag and never fails.

One idiom, in the proofs that need it: right after the `vcgen` call, `vcgen [..] <;> vc_subst`
(or `all_goals vc_subst` on its own line). Inside a `sym … => vcgen … <;> finish` block, where
no tactic step fits, the same gap is closed by `finish [.., St.setLoc]` (unfolding `setLoc`
connects `t.mem` with `s.mem` for `t = s.setLoc x v`). At the next toolchain move: delete this
module, its imports and every `vc_subst`/`St.setLoc` argument, and rebuild.
-/

namespace L

open Lean Meta Elab Tactic in
/-- Split every `∧` hypothesis of the goal into its conjuncts (recursively). -/
meta partial def splitAndHyps (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail || !d.userName.hasMacroScopes then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``And 2 then
      let tag ← g.getTag
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then
        gs[0].mvarId.setTag tag
        return ← splitAndHyps gs[0].mvarId
      else
        return g
  return g

open Lean Meta in
/-- Whether `vc_subst` may eliminate `x` by an equation with `x` on side `lhs`: a variable on the
left of `x = t` (the shape of `vcgen`'s hypotheses: the precondition's `s = s₀`, a post's
`s' = …`, `v = …`, `rs = […]`; `vcgen` names them after the program's binders, `s`, `v`, shadowed
ones print as `v✝`); on the right only an inaccessible one or a state (`hX : … = X` keeps the
theorem's `X`). -/
meta def substOK (lctx : LocalContext) (x : FVarId) (lhs : Bool) : Bool :=
  let d := lctx.get! x
  !d.isLet && (lhs || d.userName.hasMacroScopes || d.type.isConstOf `L.St)

open Lean Meta in
/-- One substitution by an equation hypothesis of `vcgen`'s (`substOK`); between two variables the
later one goes, so `s = s₀` keeps the theorem's `s₀`. With `lits = false` an equation whose other
side is a literal or a constructor (`a✝ = true`, a branch condition) is skipped, so that the
variable goes by its defining equation (`a✝ = Cond.pval …`) first. -/
meta def substOne (lits : Bool) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let lctx ← getLCtx
  for d in lctx do
    if d.isImplementationDetail || !d.userName.hasMacroScopes then continue
    let ty ← instantiateMVars d.type
    let some (_, a, b) := ty.eq? | continue
    let plain (e : Expr) : MetaM Bool := do
      if lits then return true
      return !(e.isRawNatLit || e.isLit || (← isConstructorApp e))
    -- (variable to eliminate, `symm`: it is the right side)
    let cands : List (FVarId × Bool) ←
      match a, b with
      | .fvar x, .fvar y =>
        if x == y then pure []
        else if (lctx.get! x).index > (lctx.get! y).index then
          pure <| (if substOK lctx x true then [(x, false)] else []) ++
            (if substOK lctx y false then [(y, true)] else [])
        else pure <| (if substOK lctx y false then [(y, true)] else []) ++
          (if substOK lctx x true then [(x, false)] else [])
      | .fvar x, _ => do
        pure <| if substOK lctx x true && (← plain b) then [(x, false)] else []
      | _, .fvar y => do
        pure <| if substOK lctx y false && (← plain a) then [(y, true)] else []
      | _, _ => pure []
    for (_, symm) in cands do
      try
        return some (← substCore g d.fvarId (symm := symm) (tryToSkip := true)).2
      catch _ => pure ()
  return none

open Lean Meta in
meta partial def substAll (g : MVarId) : MetaM MVarId := do
  match ← substOne false g with
  | some g' => substAll g'
  | none =>
    match ← substOne true g with
    | some g' => substAll g'
    | none => return g

/-- Split the `∧` hypotheses, substitute the variables `vcgen` introduced, close a goal by `rfl` or
`contradiction` (see the module note). Never fails. -/
syntax (name := vcSubst) "vc_subst" : tactic

open Lean Meta Elab Tactic in
@[tactic vcSubst] meta def evalVcSubst : Tactic := fun _ => do
  let g ← getMainGoal
  let g ← splitAndHyps g
  let g ← substAll g
  replaceMainGoal [g]
  evalTactic (← `(tactic| first | with_reducible rfl | with_reducible contradiction | skip))

end L
