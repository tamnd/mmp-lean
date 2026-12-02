/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneCurveDegree
import MinimalModel.Fidelity.ProjectivePlaneCanonical
import MinimalModel.Statements.Hypotheses
import MinimalModel.Surface.Points

/-!
# Fidelity: the checks F2 and F3 of part 1 of the hypothesis H3 of S5 on `ℙ²`

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement, and check F3 for a wrong variant that fails. This file does both for part 1 of the named hypothesis `SurfaceIntersectionForm` (H3) of `MinimalModel/Statements/Hypotheses.lean`, the symmetry `P · Q = Q · P` of the intersection form, on the projective plane `ℙ²`. Let `k` be an algebraically closed field of characteristic zero.

* Each prime divisor of `ℙ²` is a curve: its point has height one (`height_primeDivisor_projectivePlane`), as on each surface.
* For prime divisors `P` and `Q` of `ℙ²`, `P · Q = deg P · deg Q` (`inter_single_projectivePlane`). The intersection number `P · Q` is `deg P` times the degree of the curve `Q`, and the degree of the curve `Q` is the degree of its equation (`planeCurveDegree_eq_primeDegree`).
* F2: the model `(ℙ², 0)` is a smooth surface, and `P · Q = Q · P` for its prime divisors (`surfaceIntersectionForm_symm_projectivePlane`).
* F3: the variant of part 1 that asks `P · Q = 0` for distinct prime divisors is false, by the lines `X₀ = 0` and `X₁ = 0` of `ℙ²`, which meet with `L₀ · L₁ = 1` (`not_surfaceInterDisjoint`).
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## Prime divisors of `ℙ²` are curves -/

/-- Each prime divisor of `ℙ²` is a curve: its point has height one, since `ℙ²` is a surface. -/
theorem height_primeDivisor_projectivePlane (P : PrimeDivisor (projectivePlane k)) :
    height P.1 = 1 :=
  ((projectivePlane k).coheight_eq_one_iff_height_eq_one (projectivePlane_dim k)).mp P.2

/-! ## The intersection numbers of prime divisors -/

section Inter

variable [IsAlgClosed k] [CharZero k]

/-- For prime divisors `P` and `Q` of `ℙ²`, the intersection number of `P` with the curve of `Q` is `deg P · deg Q`. -/
theorem dot_single_projectivePlane (P Q : PrimeDivisor (projectivePlane k)) :
    (planeIntersectionData k).dot (Divisor.toReal (Finsupp.single P 1))
        ⟨Q.1, height_primeDivisor_projectivePlane Q⟩ =
      (primeDegree P : ℝ) * primeDegree Q := by
  have h1 := planeCurveDegree_eq_primeDegree Q (height_primeDivisor_projectivePlane Q)
  have h2 := planeDegreeReal_toReal (Finsupp.single P (1 : ℤ))
  rw [planeDegree_single, one_mul] at h2
  calc _ = planeDegreeReal k (Divisor.toReal (Finsupp.single P 1)) *
        planeCurveDegree ⟨Q.1, height_primeDivisor_projectivePlane Q⟩ :=
        planeIntersectionData_dot _ _
    _ = (primeDegree P : ℝ) * primeDegree Q := by
        rw [h2, h1, Int.cast_natCast, Int.cast_natCast]

/-- For prime divisors `P` and `Q` of `ℙ²`, the intersection number `P · Q` is `deg P · deg Q`. -/
theorem inter_single_projectivePlane (P Q : PrimeDivisor (projectivePlane k)) :
    Surface.inter (planeIntersectionData k) (Divisor.toReal (Finsupp.single P 1))
        (Divisor.toReal (Finsupp.single Q 1)) =
      (primeDegree P : ℝ) * primeDegree Q := by
  have hQ : Divisor.toReal (Finsupp.single Q (1 : ℤ)) = Finsupp.single Q (1 : ℝ) := by
    rw [Divisor.toReal, Finsupp.mapRange_single, Int.cast_one]
  rw [Surface.inter, hQ, Finsupp.sum_single_index (zero_mul _), one_mul,
    dif_pos (height_primeDivisor_projectivePlane Q), dot_single_projectivePlane]

/-- F2 for part 1 of H3 on `ℙ²`: the model `(ℙ², 0)` is a smooth surface, and `P · Q = Q · P` for its prime divisors `P` and `Q`, since both are `deg P · deg Q`. -/
theorem surfaceIntersectionForm_symm_projectivePlane :
    (projectivePlanePairModel k).IsSmoothSurface ∧
      ∀ P Q : PrimeDivisor (projectivePlanePairModel k).X,
        Surface.inter (projectivePlanePairModel k).I (Divisor.toReal (Finsupp.single P 1))
            (Divisor.toReal (Finsupp.single Q 1)) =
          Surface.inter (projectivePlanePairModel k).I (Divisor.toReal (Finsupp.single Q 1))
            (Divisor.toReal (Finsupp.single P 1)) := by
  refine ⟨projectivePlanePairModel_isSmoothSurface, fun P Q => ?_⟩
  have h2 := inter_single_projectivePlane (k := k) Q P
  rw [mul_comm] at h2
  exact (inter_single_projectivePlane (k := k) P Q).trans h2.symm

/-- The lines `X₀ = 0` and `X₁ = 0` of `ℙ²` are distinct: the first one lies in the chart `1`, and the second one does not. -/
theorem planeLine_zero_ne_one : planeLine k 0 ≠ planeLine k 1 := fun h => by
  have hL : planeLine k 0 = planeChartDivisor 1 (coordDivisor k 0) :=
    eq_planeChartDivisor_coord_of_notMem (k := k) (j := 1) (l := 0) rfl (planeLine_notMem 0)
  apply planeLine_notMem (k := k) 1
  rw [← h, hL]
  exact ⟨_, rfl⟩

/-- The lines `X₀ = 0` and `X₁ = 0` of `ℙ²` meet: `L₀ · L₁ = 1`. -/
theorem inter_planeLine_zero_one :
    Surface.inter (planeIntersectionData k) (Divisor.toReal (Finsupp.single (planeLine k 0) 1))
      (Divisor.toReal (Finsupp.single (planeLine k 1) 1)) = 1 := by
  have h : ∀ i, primeDegree (planeLine k i) = 1 := fun i => by
    have := planeDegree_planeLine (k := k) i
    rw [planeDegree_single, one_mul] at this
    exact_mod_cast this
  rw [inter_single_projectivePlane, h, h]
  norm_num

end Inter

variable (k) in
/-- A wrong variant of part 1 of H3: distinct prime divisors `P` and `Q` of a smooth projective surface have `P · Q = 0`. -/
def SurfaceInterDisjoint [IsAlgClosed k] : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface →
    ∀ P Q : PrimeDivisor A.X, P ≠ Q →
      Surface.inter A.I (Divisor.toReal (Finsupp.single P 1)) (Divisor.toReal (Finsupp.single Q 1)) = 0

/-- F3 for part 1 of H3: the variant that asks `P · Q = 0` for distinct prime divisors is false, since the lines `X₀ = 0` and `X₁ = 0` of `ℙ²` have `L₀ · L₁ = 1`. -/
theorem not_surfaceInterDisjoint [IsAlgClosed k] [CharZero k] : ¬ SurfaceInterDisjoint k :=
  fun h => by
    have := h _ projectivePlanePairModel_isSmoothSurface (planeLine k 0) (planeLine k 1)
      planeLine_zero_ne_one
    exact one_ne_zero ((inter_planeLine_zero_one (k := k)).symm.trans this)

end MinimalModel
