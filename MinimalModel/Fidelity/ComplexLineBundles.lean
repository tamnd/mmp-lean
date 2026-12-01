/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Kahler.ComplexLineBundle

/-!
# Fidelity: line bundles and the canonical bundle of a reduced complex space

Checks `MinimalModel/Kahler/ComplexLineBundle.lean`. It does not state S59 `KahlerThreefoldMMP`.

* F2. On an open set `V` of `ℂⁿ`, each point is regular (`regularLocus_ofOpen`). The trivial line bundle, with the frame `dz₁ ∧ ⋯ ∧ dzₙ` in the identity chart, is a canonical bundle (`isCanonical_trivial_ofOpen`): the change of coordinates is the identity, and its Jacobian determinant is `1`. So `ω_V` is locally free and `V` is `ℚ`-Gorenstein (`isQGorenstein_ofOpen`).
* F3. The power `0` is no condition: on each space whose regular locus has a canonical bundle, the trivial line bundle restricts to the `0`-th power of the canonical bundle (`hasInvertibleCanonicalPower_zero`). This is why `IsQGorenstein` asks `m > 0`.
-/

open CategoryTheory Opposite TopologicalSpace Filter

noncomputable section

namespace MinimalModel

namespace ReducedComplexSpace

variable (X : ReducedComplexSpace)

/-- **F3.** On each space whose regular locus has a canonical bundle `K`, the trivial line bundle on `X` restricts to `K ^ 0`. So the power `0` is no condition. -/
theorem hasInvertibleCanonicalPower_zero {K : X.LineBundle X.regularLocus} (hK : K.IsCanonical) :
    X.HasInvertibleCanonicalPower 0 :=
  ⟨LineBundle.trivial ⊤, K, hK, fun _ _ => 1,
    fun _ _ _ => by simp; exact (map_one _).symm,
    fun _ _ _ => by simp; exact map_one _⟩

end ReducedComplexSpace

namespace ComplexLocalModel

variable {n : ℕ} {V : Set (Fin n → ℂ)} (hV : IsOpen V)

/-- The identity chart of an open set `V` of `ℂⁿ`. -/
def regularChartTop : (ofOpen hV).toReducedComplexSpace.RegularChart n where
  domain := ⊤
  V := V
  isOpen := hV
  iso := (ofOpen hV).toLocallyRingedSpace.restrictTopIso
  iso_comp := rfl

/-- **F2.** Each point of an open set of `ℂⁿ` is regular. -/
theorem regularLocus_ofOpen : (ofOpen hV).toReducedComplexSpace.regularLocus = ⊤ :=
  eq_top_iff.mpr fun x _ => isRegularAt_ofOpen hV x

/-- **F2.** On an open set of `ℂⁿ`, the trivial line bundle is a canonical bundle: the frame is `dz₁ ∧ ⋯ ∧ dzₙ` in the identity chart, and the Jacobian determinant of the identity is `1`. -/
theorem isCanonical_trivial_ofOpen :
    (ReducedComplexSpace.LineBundle.trivial
      (ofOpen hV).toReducedComplexSpace.regularLocus).IsCanonical :=
  ⟨fun _ => n, fun _ => regularChartTop hV, fun _ => le_top, fun _ _ p hp =>
    ⟨id, Eventually.of_forall fun _ _ _ => rfl, by
      rw [ReducedComplexSpace.jacobianDet_id]
      exact ReducedComplexSpace.hasValueAt_one _ p hp⟩⟩

/-- **F2.** An open set of `ℂⁿ` is `ℚ`-Gorenstein, with index one: the trivial line bundle restricts to the canonical bundle. -/
theorem isQGorenstein_ofOpen : (ofOpen hV).toReducedComplexSpace.IsQGorenstein :=
  ⟨1, one_pos, ReducedComplexSpace.LineBundle.trivial ⊤, _, isCanonical_trivial_ofOpen hV,
    fun _ _ => 1,
    fun _ _ _ => by simp; exact (map_one _).symm,
    fun _ _ _ => by simp; exact map_one _⟩

end ComplexLocalModel

end MinimalModel

end
