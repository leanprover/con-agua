# ronsync20-fold: the proof of the ι hypotheses' prefix fold (helper of lane ronsync20)

The L code of `FoldL.lean` (`prefix_node_b`, `fold_go` and its arms, `fold_entry`; con-leche
task #670, con-ron's `prefixNodeB`/`foldPrefixGo`/`foldPrefixFast`) refines the twin. The proof
mirrors the lift walk's (`LiftRefine.lean`); the fold uses the lift walk's memo (`lfSch`, the
twin's `liftC`) and writes the lift walk's write set (`liftA`, `liftC`).

## `FoldPrefixOK` takes `HW r` and `HW us`

The stub statement in `WhnfIota.lean` gained two hypotheses:
`CoreS … → HW r → HW us → HW e → CoreSpec p n "fold_entry" …`. Without them the statement is
false: `prefix_node_b` compares the 64-bit words `r` and `us` with the `const` record's fields,
which are 32-bit (`CeRecRel`), while the twin compares the handles `decI r`, `decI us` (the low 32
bits). For `r ≥ 2^32` with the low half equal to the head's name, L answers "not a prefix node" and
the twin folds. This is the convention of the neighbouring stubs (`RuleBodyAtOK`, `ConstTyAtOK`
take `HW` of every handle argument), and `rule_body_at`, the only caller, passes its own `rec` and
`us`, for which `RuleBodyAtOK` already assumes `HW rec` and `HW us`. No L change.

## Modules

* `Arena/Fold.lean`: the generated models (`l_model`): `pnbW` (read-only, its loop `pnbW.loop1`),
  `foldW`/`fold*W`, `foldEntryW`.
* `Arena/FoldRefine.lean`: `pnb_ok` (the loop refines `prefixNodeB`, by induction on the count
  left; the views that are not the tested constructor come from the handle's tag,
  `EStore.tagOf_of_view`), the walk by fuel induction (`FGoOK`, `FArmOK`, `foldOK`), the entry
  (`foldEntryW_correct`, `foldEntry_refines` under `ArenaD`), the write set (`foldProg_closed`,
  `FoldProg.closed`).
* `Arena/ExprViewOk.lean`: `expr_view_ok`'s model and lemmas (`evoW`, `exprViewOk_spec`,
  `evo_view`), moved out of `WhnfIotaRefine5.lean` so that the fold's proof does not import the ι
  proofs; `exprViewOk_specN` is the same spec at every fuel (the form `l_model` takes).
* `Arena/CoreWalks.lean`: `keepsW_foldFast` (the fold keeps `cpl`), `foldPrefix_core :
  FoldProg p → FoldPrefixOK p`, the field `CoreWalkProg.fold : FoldProg p` and
  `CoreWalkProg.foldPrefixOK`; `KnotAllProg.iotaC` (`DefEqKnot.lean`) fills `IotaCallees`'
  `foldPrefix` from it.

`checkerProg` does not contain the fold's functions until it is regenerated; the program that
satisfies `CoreWalkProg` then needs `FoldProg checkerProg` (a `ProgHas` over `foldProg`).
