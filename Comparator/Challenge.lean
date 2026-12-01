/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Toric
import MinimalModel.Statements.Shokurov
import MinimalModel.Statements.ToricMMP
import MinimalModel.Statements.ToricFlip

/-!
# The challenge for `lake comparator`

This file states each proved top theorem of the package with its pinned statement from `MinimalModel/Statements/`, and with `sorry` in place of the proof. `lake comparator` checks that each theorem of the same name in `Comparator/Solution.lean` has exactly this type and uses only the permitted axioms. This is row Q4 of spec 14. The file is not in the main tree, so `scripts/scan.sh` does not scan it.

The first entry came at S2: `MinimalModel.Toric.toricConeTheorem`, the toric cone theorem in combinatorial form, with the pinned statement `MinimalModel.Toric.ToricConeTheorem` of `MinimalModel/Statements/Toric.lean`. At S3 came `MinimalModel.shokurovLemma`, the abstract Shokurov lemma (O-R4-1), with the pinned statement `MinimalModel.ShokurovLemma` of `MinimalModel/Statements/Shokurov.lean`. At S4 came `MinimalModel.toricMMP`, the toric minimal model program (S39), with the pinned statement `MinimalModel.ToricMMP` of `MinimalModel/Statements/ToricMMP.lean`. Also at S4 came `MinimalModel.Toric.toricFlipExists`, the existence of toric flips, and `MinimalModel.Toric.toricTermination`, the termination of the toric program, with the pinned statements `MinimalModel.Toric.ToricFlipExists` and `MinimalModel.Toric.ToricTermination` of `MinimalModel/Statements/ToricFlip.lean`. Each entry is also in `theorem_names` of `comparator.json`.
-/

/-- The toric cone theorem in combinatorial form, with the pinned statement of `MinimalModel/Statements/Toric.lean`. -/
theorem MinimalModel.Toric.toricConeTheorem : MinimalModel.Toric.ToricConeTheorem := by
  sorry

/-- The abstract Shokurov lemma (O-R4-1), with the pinned statement of `MinimalModel/Statements/Shokurov.lean`. -/
theorem MinimalModel.shokurovLemma.{u, v, w} : MinimalModel.ShokurovLemma.{u, v, w} := by
  sorry

/-- The toric minimal model program (S39), with the pinned statement of `MinimalModel/Statements/ToricMMP.lean`. -/
theorem MinimalModel.toricMMP : MinimalModel.ToricMMP := by
  sorry

/-- The existence of toric flips, with the pinned statement of `MinimalModel/Statements/ToricFlip.lean`. -/
theorem MinimalModel.Toric.toricFlipExists : MinimalModel.Toric.ToricFlipExists := by
  sorry

/-- The termination of the toric program, with the pinned statement of `MinimalModel/Statements/ToricFlip.lean`. -/
theorem MinimalModel.Toric.toricTermination : MinimalModel.Toric.ToricTermination := by
  sorry
