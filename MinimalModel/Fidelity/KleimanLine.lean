/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.KleimanVariants
import MinimalModel.Fidelity.ProjectivePlaneLength
import MinimalModel.Fidelity.ProjectiveSpaceNonVanishing

/-!
# Fidelity: an attack on S01 with both sides true

Check F4 of spec 06.3 attacks S01 (`KleimanCriterion`). One attack says that both sides of the equivalence are false for each divisor of each variety with a curve, so that S01 holds as `False ↔ False`. This file blocks it on `ℙ²`.

* The line `L` given by `X₀ = 0` is ample (`isAmple_lineRC`). It is the hyperplane `X₀ = 0` of `ℙⁿ⁺¹` with `n = 1`, and `a H` is ample for `a > 0`.
* Each nonzero class of the cone of curves of `ℙ²` is a positive multiple of the class of a line, so it takes a positive value on `L` (`projectivePlane_kleiman_line`). So both sides of S01 hold for `L`.

The divisor `D = 0` of `ℙ²` has both sides false (`projectivePlane_kleiman_zero`).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- The line `L` of `ℙ²` given by `X₀ = 0` is ample. It is the hyperplane `X₀ = 0` of `ℙⁿ⁺¹` with `n = 1`, and `a H` is ample for `a > 0`. -/
theorem isAmple_lineRC : IsAmple (lineRC k).1 := by
  change IsAmple (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)))
  rw [planeLine_zero_eq_hyperplane]
  exact isAmple_single_hyperplane (k := k) (n := 1) one_pos

variable [CharZero k]

/-- Both sides of S01 hold on `ℙ²` for the line `L`: `L` is ample, and each nonzero class `z` of the cone of curves is `t [L']` for the class of a line `L'` and some `t > 0`, so `z · L = t > 0`. -/
theorem projectivePlane_kleiman_line :
    IsAmple (lineRC k).1 ∧
      ∀ z ∈ (planeIntersectionData k).coneOfCurves, z ≠ 0 → 0 < z (lineRC k) := by
  refine ⟨isAmple_lineRC, fun z hz hz0 => ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_ray_of_mem_coneOfCurves_projectivePlane hz
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hz0 (zero_smul ℝ _)
  rw [Pi.smul_apply, curveClass_lineCurve, degreeClass_lineRC, smul_eq_mul, mul_one]
  exact lt_of_le_of_ne ht (Ne.symm ht0)

end MinimalModel

end
