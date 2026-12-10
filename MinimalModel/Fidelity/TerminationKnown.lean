/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Basic
import MinimalModel.Fidelity.PositiveNegative
import MinimalModel.Statements.TerminationKnown

/-!
# Fidelity: the checks F2 and F3 of the statements of tier T8

Checks F2 and F3 of spec 06.3 for the statements of `MinimalModel/Statements/TerminationKnown.lean`, as `hanLiuReduction_zero` and `hanLiuReduction_of_termination` do for the reduction S29:

* F3: S20 `Termination` in dimension `d` implies `BirkarTermination` in dimension `d` (`birkarTermination_of_termination`). F2: `BirkarTermination` holds in dimension zero (`birkarTermination_zero`).
* F3: S20 `Termination` in dimension four implies `AHKTermination` (`aHKTermination_of_termination`), since a klt pair is lc.
* F3: S27 `GeneralizedLcFlips` implies `HaconLiuFlips` (`haconLiuFlips_of_generalizedLcFlips`), which only adds hypotheses.
-/

universe u

namespace MinimalModel

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

/-- F3 for T8-02: termination of lc flips in dimension `d` implies `BirkarTermination` in dimension `d`. -/
theorem birkarTermination_of_termination {d : ℕ} (h : Termination k d) : BirkarTermination k d :=
  fun _ _ A hd hlc _ => h A hd hlc

/-- F2 for T8-02: `BirkarTermination` holds in dimension zero, since a variety of dimension zero has no curves. -/
theorem birkarTermination_zero : BirkarTermination k 0 :=
  birkarTermination_of_termination k (termination_zero k)

/-- F3 for T8-05: termination of lc flips in dimension four implies `AHKTermination`, since a klt pair is lc. -/
theorem aHKTermination_of_termination (h : Termination k 4) : AHKTermination k :=
  fun A hd hklt _ => h A hd hklt.isLc

/-- F3 for T8-12: S27, the flips of generalized lc pairs, implies `HaconLiuFlips`. -/
theorem haconLiuFlips_of_generalizedLcFlips (h : GeneralizedLcFlips k) : HaconLiuFlips k :=
  fun X I G hX _ _ hlc => h X I G hX hlc

end MinimalModel
