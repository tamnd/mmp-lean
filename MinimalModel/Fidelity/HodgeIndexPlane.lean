/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.ProjectivePlaneRiemannRoch
import MinimalModel.Statements.HodgeIndex
import MinimalModel.Surface.IntersectionForm

/-!
# Fidelity: the checks F2 and F3 of the Hodge index theorem on `ℙ²`

Checks F2 and F3 of spec 06.3 for the statement `MinimalModel.HodgeIndexTheorem` of `MinimalModel/Statements/HodgeIndex.lean`, on the projective plane `ℙ²` over an algebraically closed field of characteristic zero. On `ℙ²` the intersection number of two divisors is the product of their degrees, and an ample divisor has a positive degree.

* F2: the conclusion of the Hodge index theorem holds on `ℙ²` (`hodgeIndexAt_projectivePlane`). If `H · D = 0` with `H` ample, then `deg D = 0`, so `D` meets each curve with the number `0`.
* F3: each of the three conditions on `H` and `D` carries weight. Without the condition that `D` meets some curve, the statement fails for `D = 0` (`not_hodgeIndexNoCurve`). Without the condition `H · D = 0`, it fails for `H = D = L`, a line (`not_hodgeIndexNoOrthogonal`). Without the condition that `H` is ample, it fails for `H = 0` and `D = L` (`not_hodgeIndexNoAmple`). In each case `D² ≥ 0`.
-/

universe u

open AlgebraicGeometry

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- The conclusion of the Hodge index theorem for one model `A`. -/
def HodgeIndexAt (A : PairModel k) : Prop :=
  ∀ H D : Divisor ℤ A.X, IsRelAmple H A.X.str →
    Surface.inter A.I H.toReal D.toReal = 0 → (∃ C : Curve A.X, A.I.dot D.toReal C ≠ 0) →
      Surface.inter A.I D.toReal D.toReal < 0

/-- The Hodge index theorem says that its conclusion holds for each smooth projective surface. -/
theorem hodgeIndexTheorem_iff [IsAlgClosed k] :
    HodgeIndexTheorem k ↔ ∀ A : PairModel k, A.IsSmoothSurface → HodgeIndexAt A :=
  Iff.rfl

section Plane

variable [IsAlgClosed k] [CharZero k]

/-- F2 for the Hodge index theorem on `ℙ²`: the model `(ℙ², 0)` is a smooth surface, and the conclusion of the theorem holds for it. An ample divisor `H` has a positive degree, so `H · D = deg H · deg D = 0` gives `deg D = 0`, and then `D · C = deg D · deg C = 0` for each curve `C`. -/
theorem hodgeIndexAt_projectivePlane :
    (projectivePlanePairModel k).IsSmoothSurface ∧ HodgeIndexAt (projectivePlanePairModel k) := by
  refine ⟨projectivePlanePairModel_isSmoothSurface, ?_⟩
  show ∀ H D : Divisor ℤ (projectivePlane k), IsRelAmple H (projectivePlane k).str →
    Surface.inter (planeIntersectionData k) H.toReal D.toReal = 0 →
      (∃ C : Curve (projectivePlane k), (planeIntersectionData k).dot D.toReal C ≠ 0) →
        Surface.inter (planeIntersectionData k) D.toReal D.toReal < 0
  intro H D hH hHD ⟨C, hC⟩
  exfalso
  have hpos : 0 < planeDegree k H := planeDegree_pos_of_isRelAmple hH
  have hHD' : planeDegree k H * planeDegree k D = 0 := by
    rw [inter_toReal_projectivePlane] at hHD
    exact_mod_cast hHD
  have hD : planeDegree k D = 0 := (mul_eq_zero.mp hHD').resolve_left hpos.ne'
  apply hC
  rw [planeIntersectionData_dot, planeDegreeReal_toReal, hD, Int.cast_zero, zero_mul]

variable (k) in
/-- The Hodge index theorem without the condition that `D` meets some curve. -/
def HodgeIndexNoCurve : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface → ∀ H D : Divisor ℤ A.X, IsRelAmple H A.X.str →
    Surface.inter A.I H.toReal D.toReal = 0 → Surface.inter A.I D.toReal D.toReal < 0

/-- F3 for the Hodge index theorem: the variant without the condition that `D` meets some curve fails on `ℙ²` for `D = 0`. -/
theorem not_hodgeIndexNoCurve : ¬ HodgeIndexNoCurve k := fun h => by
  have h0 := h (projectivePlanePairModel k) projectivePlanePairModel_isSmoothSurface
    (Finsupp.single (planeLine k 0) 1) 0 isRelAmple_planeLine
    (by rw [Divisor.toReal_zero, Surface.inter_zero_right])
  rw [Divisor.toReal_zero, Surface.inter_zero_right] at h0
  exact lt_irrefl _ h0

/-- The self-intersection of the line `X₀ = 0` of `ℙ²` is one. -/
theorem inter_planeLine_self :
    Surface.inter (projectivePlanePairModel k).I
      (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ)))
      (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ))) = 1 := by
  show Surface.inter (planeIntersectionData k)
    (Divisor.toReal (X := projectivePlane k) (Finsupp.single (planeLine k 0) (1 : ℤ)))
    (Divisor.toReal (X := projectivePlane k) (Finsupp.single (planeLine k 0) (1 : ℤ))) = 1
  rw [inter_toReal_projectivePlane, planeDegree_planeLine]
  norm_num

/-- The line `X₀ = 0` of `ℙ²` meets the line `X₁ = 0` with the number one. -/
theorem dot_planeLine_ne_zero :
    ∃ C : Curve (projectivePlanePairModel k).X, (projectivePlanePairModel k).I.dot
      (Divisor.toReal (Finsupp.single (planeLine k 0) (1 : ℤ))) C ≠ 0 := by
  refine ⟨lineCurve k, ?_⟩
  show (planeIntersectionData k).dot
    (Divisor.toReal (X := projectivePlane k) (Finsupp.single (planeLine k 0) (1 : ℤ)))
    (lineCurve k) ≠ 0
  rw [dot_planeLine_lineCurve]
  exact one_ne_zero

variable (k) in
/-- The Hodge index theorem without the condition `H · D = 0`. -/
def HodgeIndexNoOrthogonal : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface → ∀ H D : Divisor ℤ A.X, IsRelAmple H A.X.str →
    (∃ C : Curve A.X, A.I.dot D.toReal C ≠ 0) → Surface.inter A.I D.toReal D.toReal < 0

/-- F3 for the Hodge index theorem: the variant without the condition `H · D = 0` fails on `ℙ²` for `H = D = L`, a line, since `L² = 1`. -/
theorem not_hodgeIndexNoOrthogonal : ¬ HodgeIndexNoOrthogonal k := fun h => by
  have h0 := h (projectivePlanePairModel k) projectivePlanePairModel_isSmoothSurface
    (Finsupp.single (planeLine k 0) 1) (Finsupp.single (planeLine k 0) 1) isRelAmple_planeLine
    dot_planeLine_ne_zero
  exact absurd (lt_of_eq_of_lt inter_planeLine_self.symm h0) (by norm_num)

variable (k) in
/-- The Hodge index theorem without the condition that `H` is ample. -/
def HodgeIndexNoAmple : Prop :=
  ∀ A : PairModel k, A.IsSmoothSurface → ∀ H D : Divisor ℤ A.X,
    Surface.inter A.I H.toReal D.toReal = 0 → (∃ C : Curve A.X, A.I.dot D.toReal C ≠ 0) →
      Surface.inter A.I D.toReal D.toReal < 0

/-- F3 for the Hodge index theorem: the variant without the condition that `H` is ample fails on `ℙ²` for `H = 0` and `D = L`, a line, since `L² = 1`. -/
theorem not_hodgeIndexNoAmple : ¬ HodgeIndexNoAmple k := fun h => by
  have h0 := h (projectivePlanePairModel k) projectivePlanePairModel_isSmoothSurface
    0 (Finsupp.single (planeLine k 0) 1)
    (by rw [Divisor.toReal_zero, Surface.inter_zero_left]) dot_planeLine_ne_zero
  exact absurd (lt_of_eq_of_lt inter_planeLine_self.symm h0) (by norm_num)

end Plane

end MinimalModel
