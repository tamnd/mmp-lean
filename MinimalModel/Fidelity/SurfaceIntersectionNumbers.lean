/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.IntersectionNumbers
import MinimalModel.Fidelity.BlowUpPlaneCanonical
import MinimalModel.Fidelity.ProjectivePlaneCanonical

/-!
# Fidelity: the checks F2 and F3 of the hypothesis H6 of S5

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement, and check F3 for a wrong variant that fails. This file does both for the named hypothesis `IntersectionNumberBasics` (H6) of `MinimalModel/Statements/IntersectionNumbers.lean`, on the projective plane `ℙ²` and on its blow-up `F₁` at a point. Let `k` have characteristic zero.

* `IntersectionNumberBasicsAt X` is the conclusion of H6 for one surface `X`, so that H6 says that it holds for each smooth projective surface (`intersectionNumberBasics_iff`).
* F2: `ℙ²` and `F₁` are smooth projective surfaces, so H6 applies to them (`projectivePlane_isSmoothProjectiveSurface`, `blowUpPlane_isSmoothProjectiveSurface`).
* F2, the consequence on `ℙ²`: with H6, each `IntersectionData` of `ℙ²` takes the value `deg D · deg C` on each divisor `D` and each curve `C` (`dot_projectivePlane_of_intersectionNumberBasics`). This is the value of the instance `planeIntersectionData`, so H6 agrees with it.
* F3: the variant of part 2 without the condition that `C` is not in the support of `D` is false, by the exceptional curve `E` of `F₁`: `E` is effective and `E · E = -1` (`not_intersectionNumberBasicsAnySupport`).

Part 1 of H6 is not proved here for `ℙ²`: it needs that a principal divisor on a curve has degree zero, which is not in Lean.
-/

universe u

open AlgebraicGeometry CategoryTheory Order

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-- The conclusion of `IntersectionNumberBasics` for one surface `X`. -/
def IntersectionNumberBasicsAt (X : NormalVariety k) : Prop :=
  (∀ D : Divisor ℤ X, IsCartier D → ∀ (C : Curve X) (d d' : ℤ),
    IsIntersectionNumber D C d → IsIntersectionNumber D C d' → d = d') ∧
  ∀ D : Divisor ℤ X, IsCartier D → 0 ≤ D → ∀ C : Curve X, C.1 ∉ D.supp → ∀ d : ℤ,
    IsIntersectionNumber D C d → 0 ≤ d ∧ ((∃ p ∈ D.supp, C.1 ⤳ p) → 1 ≤ d)

/-- H6 says that its conclusion holds for each smooth projective surface. -/
theorem intersectionNumberBasics_iff [IsAlgClosed k] :
    IntersectionNumberBasics k ↔ ∀ X : NormalVariety k, IsProjective X → X.IsSmooth → X.dim = 2 →
      IntersectionNumberBasicsAt X :=
  Iff.rfl

variable (k) in
/-- F2 for H6 on `ℙ²`: the projective plane is a smooth projective surface. -/
theorem projectivePlane_isSmoothProjectiveSurface :
    IsProjective (projectivePlane k) ∧ (projectivePlane k).IsSmooth ∧ (projectivePlane k).dim = 2 :=
  ⟨isProjective_projectivePlane, isSmooth_projectivePlane k, projectivePlane_dim k⟩

variable (k) in
/-- F2 for H6 on `F₁`: the blow-up of `ℙ²` at a point is a smooth projective surface. -/
theorem blowUpPlane_isSmoothProjectiveSurface :
    IsProjective (blowUpPlane k) ∧ (blowUpPlane k).IsSmooth ∧ (blowUpPlane k).dim = 2 :=
  ⟨isProjective_blowUpPlane, isSmooth_blowUpPlane k, blowUpPlane_dim k⟩

/-- The consequence of H6 on `ℙ²`: let `k` have characteristic zero. Then each `IntersectionData` of `ℙ²` takes the value `deg D · deg C` on a divisor `D` and a curve `C`, the value of `planeIntersectionData`. Part 1 of H6 makes the integer of the field `dot_cartier` equal to the intersection number `deg D · deg C` of `isIntersectionNumber_projectivePlane`. -/
theorem dot_projectivePlane_of_intersectionNumberBasics [IsAlgClosed k] [CharZero k]
    (h : IntersectionNumberBasics k) (I : IntersectionData (projectivePlane k))
    (D : Divisor ℤ (projectivePlane k)) (C : Curve (projectivePlane k)) :
    I.dot D.toReal C = ((planeDegree k D * planeCurveDegree C : ℤ) : ℝ) := by
  obtain ⟨hP, hS, hd⟩ := projectivePlane_isSmoothProjectiveSurface k
  obtain ⟨d, hdI, hdot⟩ := I.dot_cartier D (isCartier_projectivePlane D) C
  rw [hdot, (h _ hP hS hd).1 D (isCartier_projectivePlane D) C d _ hdI
    (isIntersectionNumber_projectivePlane D C)]

variable (k) in
/-- The variant of H6 whose part 2 drops the condition that `C` is not in the support of `D`: the intersection number of an effective Cartier divisor with each curve is nonnegative. -/
def IntersectionNumberBasicsAnySupport [IsAlgClosed k] : Prop :=
  ∀ X : NormalVariety k, IsProjective X → X.IsSmooth → X.dim = 2 →
    ∀ D : Divisor ℤ X, IsCartier D → 0 ≤ D → ∀ (C : Curve X) (d : ℤ),
      IsIntersectionNumber D C d → 0 ≤ d

/-- F3 for H6: let `k` have characteristic zero. The variant `IntersectionNumberBasicsAnySupport` is false. The exceptional curve `E` of `F₁` is an effective Cartier divisor, and the field `dot_cartier` of `blowUpIntersectionData` gives an integer `d` with `IsIntersectionNumber E E d` and `d = E · E = -1`. -/
theorem not_intersectionNumberBasicsAnySupport [IsAlgClosed k] [CharZero k] :
    ¬ IntersectionNumberBasicsAnySupport k := by
  intro h
  obtain ⟨hP, hS, hd⟩ := blowUpPlane_isSmoothProjectiveSurface k
  obtain ⟨d, hdI, hdot⟩ := (blowUpIntersectionData k).dot_cartier
    (Finsupp.single (blowUpExceptional k) 1) (isCartier_blowUpPlane _) (blowUpECurve k)
  have h0 := h _ hP hS hd _ (isCartier_blowUpPlane _) (Finsupp.single_nonneg.mpr zero_le_one) _ d hdI
  have h1 : (d : ℝ) = -1 := by
    rw [← hdot]
    exact dot_exceptional_exceptional
  have h2 : d = -1 := by exact_mod_cast h1
  omega

end MinimalModel
