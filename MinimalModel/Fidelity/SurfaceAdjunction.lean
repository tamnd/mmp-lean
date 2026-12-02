/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Hypotheses
import MinimalModel.Fidelity.BlowUpPlaneCanonical
import MinimalModel.Fidelity.ProjectivePlaneCanonical
import MinimalModel.Fidelity.ProjectivePlaneLength

/-!
# Fidelity: the checks F2 and F3 of the adjunction part of the hypothesis H3 of S5

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement, and check F3 for a wrong variant that fails. This file does both for parts 2 and 3 of the named hypothesis `SurfaceIntersectionForm` (H3) of `MinimalModel/Statements/Hypotheses.lean`, on the projective plane `ℙ²` and on its blow-up `F₁` at a point. Let `k` have characteristic zero.

* `adjunctionNumber A E hE` is the number `E² + K · E` of parts 2 and 3 of H3 for the curve of a prime divisor `E` of height one.
* F2 on `ℙ²`: the model `(ℙ², 0)` is a smooth surface, and the line `L` given by `X₁ = 0` has `L² = 1` and `K · L = -3`. So `L² + K · L = -2`, and `L` is rational, as part 3 of H3 asks (`adjunctionNumber_projectivePlane_line`).
* F2 on `F₁`: the model `(F₁, 0)` is a smooth surface, and its exceptional curve `E` has `E² = -1` and `K · E = -1`, so `E² + K · E = -2` (`adjunctionNumber_blowUpPlane_exceptional`).
* F3: the variant of part 2 with the bound `-1` in place of `-2` is false, by the line of `ℙ²` (`not_surfaceAdjunctionMinusOne`). The variant of part 3 that also asks `E² < 0` is false, by the same line, whose square is `1` (`not_surfaceAdjunctionNegative`). So part 3 cannot say that each curve with `E² + K · E = -2` is contracted.

Part 1 of H3 is checked on `ℙ²` in `MinimalModel/Fidelity/ProjectivePlaneSymmetry.lean`. The local rings of the line in part 3 are checked in `MinimalModel/Fidelity/ProjectivePlaneLineDVR.lean`.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- The number `E² + K · E` of parts 2 and 3 of `SurfaceIntersectionForm` for the curve of a prime divisor `E` of height one. -/
def adjunctionNumber (A : PairModel k) (E : PrimeDivisor A.X) (hE : height E.1 = 1) : ℝ :=
  A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ + A.I.dot A.P.KΔ ⟨E.1, hE⟩

/-- F2 for parts 2 and 3 of H3 on `ℙ²`: the model `(ℙ², 0)` is a smooth surface, its line `L` given by `X₁ = 0` has `L² + K · L = 1 - 3 = -2`, and `L` is rational. -/
theorem adjunctionNumber_projectivePlane_line [CharZero k] :
    (projectivePlanePairModel k).IsSmoothSurface ∧
      adjunctionNumber (projectivePlanePairModel k) (planeLine k 1) height_planeLine_one = -2 ∧
      Curve.IsRational (⟨(planeLine k 1).1, height_planeLine_one⟩ : Curve (projectivePlane k)) := by
  refine ⟨projectivePlanePairModel_isSmoothSurface, ?_, lineCurve_isRational⟩
  change (planeIntersectionData k).dot (Divisor.toReal (Finsupp.single (planeLine k 1) 1))
      (lineCurve k) + (planeIntersectionData k).dot (projectivePlanePair k).KΔ (lineCurve k) = -2
  rw [dot_planeLine_lineCurve, dot_projectivePlaneCanonical_lineCurve]
  norm_num

/-- F2 for part 2 of H3 on `F₁`: the model `(F₁, 0)` is a smooth surface, and its exceptional curve `E` has `E² + K · E = -1 - 1 = -2`. -/
theorem adjunctionNumber_blowUpPlane_exceptional [CharZero k] :
    (blowUpPlanePairModel k).IsSmoothSurface ∧
      adjunctionNumber (blowUpPlanePairModel k) (blowUpExceptional k) height_blowUpExceptional =
        -2 := by
  refine ⟨blowUpPlanePairModel_isSmoothSurface, ?_⟩
  change (blowUpIntersectionData k).dot
      (Divisor.toReal (Finsupp.single (blowUpExceptional k) 1)) (blowUpECurve k) +
    (blowUpIntersectionData k).dot (blowUpPlanePair k).KΔ (blowUpECurve k) = -2
  rw [dot_exceptional_exceptional, dot_blowUpPlaneCanonical_exceptional]
  norm_num

variable (k) in
/-- A wrong variant of part 2 of H3: `E² + K · E ≥ -1` for each curve `E` of a smooth projective surface. -/
def SurfaceAdjunctionMinusOne [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface →
    ∀ (E : PrimeDivisor A.X) (hE : height E.1 = 1), -1 ≤ adjunctionNumber A E hE

/-- F3 for part 2 of H3: the variant with the bound `-1` is false, since the line of `ℙ²` has `L² + K · L = -2`. -/
theorem not_surfaceAdjunctionMinusOne [IsAlgClosed k] [CharZero k] :
    ¬ SurfaceAdjunctionMinusOne k := fun h => by
  obtain ⟨hA, hL, -⟩ := adjunctionNumber_projectivePlane_line (k := k)
  have := h _ hA (planeLine k 1) height_planeLine_one
  rw [hL] at this
  norm_num at this

variable (k) in
/-- A wrong variant of part 3 of H3: a curve `E` with `E² + K · E = -2` also has `E² < 0`. -/
def SurfaceAdjunctionNegative [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface →
    ∀ (E : PrimeDivisor A.X) (hE : height E.1 = 1), adjunctionNumber A E hE = -2 →
      A.I.dot (Divisor.toReal (Finsupp.single E 1)) ⟨E.1, hE⟩ < 0

/-- F3 for part 3 of H3: the variant that also asks `E² < 0` is false, since the line of `ℙ²` has `L² + K · L = -2` and `L² = 1`. -/
theorem not_surfaceAdjunctionNegative [IsAlgClosed k] [CharZero k] :
    ¬ SurfaceAdjunctionNegative k := fun h => by
  obtain ⟨hA, hL, -⟩ := adjunctionNumber_projectivePlane_line (k := k)
  have := h _ hA (planeLine k 1) height_planeLine_one hL
  change (planeIntersectionData k).dot (Divisor.toReal (Finsupp.single (planeLine k 1) 1))
      (lineCurve k) < 0 at this
  rw [dot_planeLine_lineCurve] at this
  norm_num at this

end MinimalModel
