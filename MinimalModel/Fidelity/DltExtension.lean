/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BoundednessModels
import MinimalModel.Statements.DltExtension

/-!
# Fidelity: the checks F2 and F3 of the statement of row T9-04

Checks F2 and F3 of spec 06.3 for the statement `DHPReduction` of `MinimalModel/Statements/DltExtension.lean`.

* F2: the hypothesis `DltBoundaryNonVanishing` holds in dimension zero (`dltBoundaryNonVanishing_zero`). A variety of dimension zero has no prime divisor, so the reduced boundary is zero there.
* F3: the conclusion `KltGoodMinimalModels` in dimension `n` implies `DHPReduction` in dimension `n` (`dhpReduction_of_kltGoodMinimalModels`), as `hashizumeReduction_of_nonVanishing` does for row T9-07.
-/

universe u

namespace MinimalModel

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- F2 for T9-04: `DltBoundaryNonVanishing` holds in dimension zero, where no pair has a reduced boundary. -/
theorem dltBoundaryNonVanishing_zero : DltBoundaryNonVanishing k 0 := by
  intro A hd _ _ _ _ hS
  have := isEmpty_primeDivisor_of_dim_eq_zero hd
  obtain ⟨P, _⟩ := hS
  exact isEmptyElim P

/-- F3 for T9-04: good minimal models of klt pairs with `κ ≥ 0` in dimension `n` imply `DHPReduction` in dimension `n`. -/
theorem dhpReduction_of_kltGoodMinimalModels {n : ℕ} (h : KltGoodMinimalModels k n) :
    DHPReduction k n :=
  fun _ => h

end MinimalModel
