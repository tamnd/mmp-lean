/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Basic
import MinimalModel.Statements.Models
import MinimalModel.Statements.NonVanishingReduction

/-!
# Fidelity: the check F3 of the statement of tier T9

Checks F3 of spec 06.3 for the statement `HashizumeReduction` of `MinimalModel/Statements/NonVanishingReduction.lean`, as `hanLiuReduction_of_termination` does for the reduction S29: S41 `NonVanishing` and S33 `MinimalModelConj` in each dimension up to `n` imply `HashizumeReduction` in dimension `n` (`hashizumeReduction_of_nonVanishing`), since a klt pair is lc.
-/

universe u

namespace MinimalModel

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- F3 for T9-07: S41 and S33 in each dimension up to `n` imply `HashizumeReduction` in dimension `n`. -/
theorem hashizumeReduction_of_nonVanishing {n : ℕ}
    (h : ∀ m ≤ n, NonVanishing k m ∧ MinimalModelConj k m) : HashizumeReduction k n :=
  fun _ m hm => ⟨(h m hm).1, fun A hd hklt hpe => (h m hm).2 A hd hklt.isLc hpe⟩

end MinimalModel
