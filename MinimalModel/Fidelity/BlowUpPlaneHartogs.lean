/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.BlowUpPlaneTorus
import MinimalModel.Fidelity.SmoothLc

/-!
# The Hartogs property on the affine plane, on the charts, and on `F₁`

The criteria of `MinimalModel/Fidelity/SmoothLc.lean` and `MinimalModel/Fidelity/LogLc.lean` use the Hartogs property at each point: a rational function with no pole along the prime divisors through `x` is regular at `x`. This file proves it on the affine plane and on the blow-up `F₁` of `ℙ²` at a point.

* The affine plane `𝔸²` is the affine space `𝔸ⁿ` with `n = 2`, so it has the Hartogs property at each point (`MinimalModel.isHartogsAt_affinePlane`).
* Let `φ : 𝔸² ⟶ X` be a chart. A rational function on `X` is regular at `φ y` exactly when its image on the chart is regular at `y` (`MinimalModel.PlaneChart.mem_stalkSubring_hom_iff`). So `X` has the Hartogs property at each point of the range of the chart (`MinimalModel.PlaneChart.isHartogsAt`).
* The four charts cover `F₁`, so `F₁` has the Hartogs property at each point (`MinimalModel.isHartogsAt_blowUpPlane`).
-/

universe u

open AlgebraicGeometry

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- The affine plane has the Hartogs property at each point. It is the affine space `𝔸ⁿ` with `n = 2`. -/
theorem isHartogsAt_affinePlane (y : (affinePlane k).toScheme) : IsHartogsAt y :=
  AffSpace.isHartogsAt (k := k) 2 y

namespace PlaneChart

variable {X : NormalVariety k} (φ : PlaneChart X)

/-- A rational function on `X` is regular at the point `φ y` of the chart exactly when its image on the chart is regular at `y`. -/
theorem mem_stalkSubring_hom_iff (y : (affinePlane k).toScheme) (g : FF X) :
    g ∈ stalkSubring (φ.hom y) ↔ φ.equiv g ∈ stalkSubring y := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨stalkRingEquivOfIsOpenImmersion φ.hom y s,
      (functionFieldEquivOfIsOpenImmersion_algebraMap φ.hom y s).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨(stalkRingEquivOfIsOpenImmersion φ.hom y).symm t, ?_⟩
    apply φ.equiv.injective
    refine (functionFieldEquivOfIsOpenImmersion_algebraMap φ.hom y _).trans ?_
    rw [RingEquiv.apply_symm_apply]
    exact ht

/-- `X` has the Hartogs property at each point of the range of a chart, because the affine plane has it. -/
theorem isHartogsAt (y : (affinePlane k).toScheme) : IsHartogsAt (φ.hom y) := by
  intro f hf h
  rw [φ.mem_stalkSubring_hom_iff]
  refine isHartogsAt_affinePlane y _ ((map_ne_zero _).mpr hf) fun Q hQ => ?_
  rw [← φ.ordAt_divisor]
  exact h _ (hQ.map φ.hom.continuous)

end PlaneChart

/-- The blow-up `F₁` of `ℙ²` at a point has the Hartogs property at each point, because its four charts cover it. -/
theorem isHartogsAt_blowUpPlane (x : (blowUpPlane k).toScheme) : IsHartogsAt x := by
  obtain ⟨c, y, rfl⟩ := exists_mem_range_blowUpChart k x
  exact (blowUpPlaneChart k c).isHartogsAt y

end MinimalModel
