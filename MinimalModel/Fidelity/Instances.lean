/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Foundations
import MinimalModel.Statements.LowDim
import MinimalModel.Statements.Termination
import MinimalModel.Statements.Models
import MinimalModel.Statements.Abundance
import MinimalModel.Statements.Boundedness
import MinimalModel.Statements.Effective
import MinimalModel.Statements.OtherSettings

/-!
# Fidelity: the field of each statement of families A to H

The statements of families A to G of spec 06.2 are stated over an algebraically closed field of characteristic zero (spec 06.2.3). Each statement must have the instance arguments `[IsAlgClosed k]` and `[CharZero k]` in its type.

Lean adds an instance argument of a `variable` line to a definition only when the definition uses it. The statements do not use `IsAlgClosed k` or `CharZero k`, so a `variable` line with these instances does not put them in the type. Then the statement is about each field. Each statement of the family files must therefore have the instances in its own signature.

The command below fails the build when a statement of a family file does not have these instance arguments. It checks each definition of the seven family files of families A to G and of `OtherSettings.lean` (family H) whose value is a `Prop`. The table `special` gives the statements and the definitions of the vocabulary with other instance arguments:

* `KleimanCriterion` (S01) holds in each characteristic, so it has `[IsAlgClosed k]` only.
* `CharP3foldLcMMP` (S58) is over a perfect field of characteristic `p` (spec 06.2.3), so it has `[PerfectField k]` and `[CharP k p]`, and no `CharZero k`. The field is not algebraically closed in the source, so the statement does not assume it.
* `AlgIntFoliationMMP` (S60) of `OtherSettings.lean` has the default instances, so it is not in the table. Its vocabulary is in `Foliations.lean`, which is not a family file.
* `KahlerThreefoldMMP` (S59) of family H is about compact Kähler spaces over `ℂ`, so it has no field. It is in its own file `KahlerMMP.lean`, which is not a family file.
* `IsEpsLc` and `PairModel.IsSmoothSurface` are definitions of the vocabulary, not statements, so they have no required instances.

The command also checks itself: it must find the two missing instances of `IsEpsLc`, which is stated over each field.
-/

open Lean Meta Elab Command

run_cmd do
  let env ← getEnv
  let families : List Name := [`MinimalModel.Statements.Foundations, `MinimalModel.Statements.LowDim,
    `MinimalModel.Statements.Termination, `MinimalModel.Statements.Models,
    `MinimalModel.Statements.Abundance, `MinimalModel.Statements.Boundedness,
    `MinimalModel.Statements.Effective, `MinimalModel.Statements.OtherSettings]
  let default : List Name := [`IsAlgClosed, `CharZero]
  let special : List (Name × List Name) := [(`MinimalModel.KleimanCriterion, [`IsAlgClosed]),
    (`MinimalModel.CharP3foldLcMMP, [`PerfectField, `CharP]),
    (`MinimalModel.IsEpsLc, []), (`MinimalModel.PairModel.IsSmoothSurface, [])]
  -- The classes of `required` that are not the class of an instance argument of the type of `n`.
  let missing (n : Name) (required : List Name) : CommandElabM (List Name) := liftTermElabM do
    let some info := env.find? n | throwError "{n} is not a declaration"
    forallTelescope info.type fun xs _ => do
      let mut found : List Name := []
      for x in xs do
        if (← x.fvarId!.getBinderInfo).isInstImplicit then
          if let some c := (← inferType x).getAppFn.constName? then
            found := c :: found
      return required.filter (· ∉ found)
  -- The check must see that `IsEpsLc` has neither instance.
  unless (← missing `MinimalModel.IsEpsLc default) == default do
    throwError "the check of the instances does not see the missing instances of IsEpsLc"
  for (n, _) in special do
    unless env.contains n do
      throwError "{n} is in the table of the check of the instances, but it is not a declaration"
  for m in families do
    let some idx := env.getModuleIdx? m | throwError "the module {m} is not imported"
    let mut checked := 0
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some (.defnInfo info) := env.find? n | continue
      if n.isInternalDetail then continue
      let isProp ← liftTermElabM <| forallTelescope info.type fun _ b => return b.isProp
      unless isProp do continue
      let required := (special.lookup n).getD default
      let absent ← missing n required
      unless absent.isEmpty do
        throwError "the statement {n} of {m} does not have the instance arguments {absent}; put them in its signature"
      checked := checked + 1
    if checked == 0 then
      throwError "the check of the instances found no statement in {m}"
