/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Basic
import MinimalModel.Statements.ModelsInduction

/-!
# Fidelity: the check F3 of the statements of tier T7

Checks F3 of spec 06.3 for the statements of `MinimalModel/Statements/ModelsInduction.lean`, as `hanLiuReduction_of_termination` does for the reduction S29. Each check shows that a stronger statement implies the new one, so the new statement is not stronger than its source:

* the flips in dimension `n + 1` imply `HaconMcKernanFlips` in dimension `n` (`haconMcKernanFlips_of_qKltFlips`);
* S33 `MinimalModelConj` in dimension `d` implies `BirkarWeakNonVanishing` in dimension `d` (`birkarWeakNonVanishing_of_minimalModelConj`), since a klt pair is lc;
* S38 in each dimension implies `StrongSarkisovLe4` (`strongSarkisovLe4_of_strongSarkisov`).
-/

universe u

namespace MinimalModel

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- F3 for T7-01: the flips of `ℚ`-factorial klt pairs in dimension `n + 1` imply `HaconMcKernanFlips` in dimension `n`. -/
theorem haconMcKernanFlips_of_qKltFlips {n : ℕ} (h : QKltFlips k (n + 1)) :
    HaconMcKernanFlips k n :=
  fun _ _ => h

/-- F3 for T7-05: S33, the existence of minimal models of lc pairs in dimension `d`, implies `BirkarWeakNonVanishing` in dimension `d`, since a klt pair is lc. -/
theorem birkarWeakNonVanishing_of_minimalModelConj {d : ℕ} (h : MinimalModelConj k d) :
    BirkarWeakNonVanishing k d :=
  fun _ A hd hklt hpe => h A hd hklt.isLc hpe

/-- F3 for T7-08: S38 in each dimension implies `StrongSarkisovLe4`. -/
theorem strongSarkisovLe4_of_strongSarkisov (h : ∀ n, StrongSarkisov k n) :
    StrongSarkisovLe4 k :=
  fun n _ => h n

end MinimalModel
