/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Hypotheses
import MinimalModel.Fidelity.BasepointLowDim
import MinimalModel.Fidelity.BlowUpPlaneDivisors
import MinimalModel.Fidelity.LcTrivial
import MinimalModel.Fidelity.ProjectivePlaneF2

/-!
# Fidelity: the checks F2 and F3 of the hypotheses H1 and H4 of S5

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement, and check F3 for a wrong variant that fails. This file does both for the named hypotheses `RegularSurfacePoints` (H1) and `FreeContraction` (H4) of `MinimalModel/Statements/Hypotheses.lean`, on the projective plane `ℙ²` and on its blow-up `F₁` at a point.

* `RegularSurfacePointsAt X` is the conclusion of H1 for one surface `X`, so that H1 says that it holds for each `X` of dimension 2 (`regularSurfacePoints_iff`). A smooth variety is smooth at each point (`NormalVariety.isSmoothAt_of_isSmooth`). So the conclusion holds for a smooth surface on which each divisor is Cartier (`regularSurfacePointsAt_of_isSmooth`).
* F2 for H1: `ℙ²` and `F₁` are smooth of dimension 2, each of their divisors is Cartier, and the conclusion of H1 holds for them (`regularSurfacePointsAt_projectivePlane`, `regularSurfacePointsAt_blowUpPlane`).
* F3 for H1: the variant in which each divisor of a smooth surface is principal, and not only Cartier, is false: the line `L` of `ℙ²` has degree one, and a principal divisor has degree zero (`not_isPrincipal_planeLine`, `not_regularSurfacePointsPrincipal`).
* `FreeContractionAt X L` is the conclusion of H4 for one projective variety `X` and one free divisor `L` (`freeContraction_iff`).
* F2 for H4: let `k` have characteristic zero. The divisor `0` of `ℙ²` is free, and the structure morphism `ℙ² → Spec k` is a contraction for it: it contracts each curve `C`, and `0 · C = 0` (`freeContractionAt_projectivePlane_zero`).
* F3 for H4: the variant in which the function `φ` that makes `L` principal is chosen before the point `y` of `Y` is false on `ℙ²` with `L` the line. The inverse images of the neighbourhoods cover `ℙ²`, so the variant makes `L` principal on all of `ℙ²` (`isPrincipal_of_freeContractionOneFunction`, `not_freeContractionOneFunction`).

The instance of H4 with `L` the line and `f` the identity of `ℙ²` needs that `L · C = 0` fails for each curve `C`, which needs that the intersection numbers of `IsIntersectionNumber` are unique. This is not in Lean (see `docs/fidelity/F4.md`, S12).
-/

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## H1: the local algebra of the points of a surface -/

section RegularSurfacePoints

/-- The conclusion of `RegularSurfacePoints` for one surface `X`. -/
def RegularSurfacePointsAt (X : NormalVariety k) : Prop :=
  (X.IsSmooth → ∀ D : Divisor ℤ X, IsCartier D) ∧
    ∀ x : X.toScheme, IsClosed ({x} : Set X.toScheme) → ∀ u v : X.toScheme.presheaf.stalk x,
      IsLocalRing.maximalIdeal (X.toScheme.presheaf.stalk x) = Ideal.span {u, v} → X.IsSmoothAt x

/-- H1 says that its conclusion holds for each normal variety of dimension 2. -/
theorem regularSurfacePoints_iff [IsAlgClosed k] :
    RegularSurfacePoints k ↔ ∀ X : NormalVariety k, X.dim = 2 → RegularSurfacePointsAt X :=
  Iff.rfl

/-- A smooth variety is smooth at each point: the open set is the whole variety. -/
theorem NormalVariety.isSmoothAt_of_isSmooth {X : NormalVariety k} (h : X.IsSmooth)
    (x : X.toScheme) : X.IsSmoothAt x :=
  ⟨⊤, TopologicalSpace.Opens.mem_top x, by
    have : Smooth X.str := h
    infer_instance⟩

/-- The conclusion of H1 holds for a smooth variety on which each divisor is Cartier. -/
theorem regularSurfacePointsAt_of_isSmooth {X : NormalVariety k} (h : X.IsSmooth)
    (hC : ∀ D : Divisor ℤ X, IsCartier D) : RegularSurfacePointsAt X :=
  ⟨fun _ => hC, fun x _ _ _ _ => X.isSmoothAt_of_isSmooth h x⟩

/-- F2 for H1 on `ℙ²`: `ℙ²` is a smooth surface, and the conclusion of H1 holds for it. -/
theorem regularSurfacePointsAt_projectivePlane :
    (projectivePlane k).dim = 2 ∧ (projectivePlane k).IsSmooth ∧
      RegularSurfacePointsAt (projectivePlane k) :=
  ⟨projectivePlane_dim k, isSmooth_projectivePlane k,
    regularSurfacePointsAt_of_isSmooth (isSmooth_projectivePlane k) isCartier_projectivePlane⟩

/-- F2 for H1 on `F₁`: the blow-up of `ℙ²` at a point is a smooth surface, and the conclusion of H1 holds for it. -/
theorem regularSurfacePointsAt_blowUpPlane :
    (blowUpPlane k).dim = 2 ∧ (blowUpPlane k).IsSmooth ∧
      RegularSurfacePointsAt (blowUpPlane k) :=
  ⟨blowUpPlane_dim k, isSmooth_blowUpPlane k,
    regularSurfacePointsAt_of_isSmooth (isSmooth_blowUpPlane k) isCartier_blowUpPlane⟩

/-- The line `X₀ = 0` of `ℙ²` is not principal: its degree is one, and a principal divisor has degree zero. -/
theorem not_isPrincipal_planeLine : ¬ IsPrincipal (Finsupp.single (planeLine k 0) (1 : ℤ)) :=
  fun ⟨_, hφ⟩ => by
    have h := planeDegree_eq_zero_of_isDivOn hφ
    rw [planeDegree_single, primeDegree_planeLine_zero] at h
    norm_num at h

variable (k) in
/-- A wrong variant of the first part of H1: each divisor of a smooth surface is principal. -/
def RegularSurfacePointsPrincipal [IsAlgClosed k] : Prop :=
  ∀ X : NormalVariety k, X.dim = 2 → X.IsSmooth → ∀ D : Divisor ℤ X, IsPrincipal D

/-- F3 for H1: the variant with `IsPrincipal` in place of `IsCartier` is false on `ℙ²`. -/
theorem not_regularSurfacePointsPrincipal [IsAlgClosed k] : ¬ RegularSurfacePointsPrincipal k :=
  fun h => not_isPrincipal_planeLine (h _ (projectivePlane_dim k) (isSmooth_projectivePlane k) _)

end RegularSurfacePoints

/-! ## H4: the contraction defined by a free divisor -/

section FreeContraction

/-- The conclusion of `FreeContraction` for one projective variety `X` and one free divisor `L`. -/
def FreeContractionAt (X : NormalVariety k) (L : Divisor ℤ X) : Prop :=
  ∃ (Y : NormalVariety k) (f : X.toScheme ⟶ Y.toScheme), f ≫ Y.str = X.str ∧
    IsContraction f ∧ IsProjective Y ∧
    (∀ C : Curve X, IsContracted f C ↔ IsIntersectionNumber L C 0) ∧
    ∀ y : Y.toScheme, ∃ V : Y.toScheme.Opens, y ∈ V ∧
      ∃ φ : FF X, IsDivOn L φ (f ⁻¹ᵁ V : Set X.toScheme)

/-- H4 says that its conclusion holds for each free divisor of each projective normal variety. -/
theorem freeContraction_iff [IsAlgClosed k] :
    FreeContraction k ↔ ∀ X : NormalVariety k, IsProjective X → ∀ L : Divisor ℤ X, IsFree L →
      FreeContractionAt X L :=
  Iff.rfl

/-- F2 for H4 on `ℙ²` with `L = 0`: `ℙ²` is projective, `0` is free, and the structure morphism `ℙ² → Spec k` is the contraction of `0`. It contracts each curve `C`, and `0 · C = 0`. The divisor `0` is the divisor of `1` on all of `ℙ²`. -/
theorem freeContractionAt_projectivePlane_zero [CharZero k] :
    IsProjective (projectivePlane k) ∧ IsFree (0 : Divisor ℤ (projectivePlane k)) ∧
      FreeContractionAt (projectivePlane k) 0 := by
  refine ⟨isProjective_projectivePlane, isFree_zero, pointVariety k, (projectivePlane k).str,
    Category.comp_id _, isContraction_projectivePlane_str, pointVariety_isProjective k,
    fun C => ?_, fun y => ⟨⊤, TopologicalSpace.Opens.mem_top y, 1, isDivOn_zero_one _⟩⟩
  have h := isIntersectionNumber_projectivePlane (0 : Divisor ℤ (projectivePlane k)) C
  rw [map_zero, zero_mul] at h
  exact ⟨fun _ => h, fun _ => isContracted_projectivePlane_str C⟩

variable (k) in
/-- A wrong variant of H4: the function `φ` with `L = div φ` on the inverse image of a neighbourhood of `y` is chosen before the point `y`. -/
def FreeContractionOneFunction [IsAlgClosed k] : Prop :=
  ∀ X : NormalVariety k, IsProjective X → ∀ L : Divisor ℤ X, IsFree L →
    ∃ (Y : NormalVariety k) (f : X.toScheme ⟶ Y.toScheme), f ≫ Y.str = X.str ∧
      IsContraction f ∧ IsProjective Y ∧
      (∀ C : Curve X, IsContracted f C ↔ IsIntersectionNumber L C 0) ∧
      ∃ φ : FF X, ∀ y : Y.toScheme, ∃ V : Y.toScheme.Opens, y ∈ V ∧
        IsDivOn L φ (f ⁻¹ᵁ V : Set X.toScheme)

/-- The variant `FreeContractionOneFunction` makes each free divisor principal: the generic point of each prime divisor `P` is in the inverse image of a neighbourhood of its image. -/
theorem isPrincipal_of_freeContractionOneFunction [IsAlgClosed k]
    (h : FreeContractionOneFunction k) {X : NormalVariety k} (hX : IsProjective X)
    {L : Divisor ℤ X} (hL : IsFree L) : IsPrincipal L := by
  obtain ⟨Y, f, -, -, -, -, φ, hφ⟩ := h X hX L hL
  have hne : φ ≠ 0 := by
    obtain ⟨V, -, hV⟩ := hφ (f.base (genericPoint X.toScheme))
    exact hV.1
  refine ⟨φ, hne, fun P _ => ?_⟩
  obtain ⟨V, hy, hV⟩ := hφ (f.base P.1)
  exact hV.2 P hy

/-- F3 for H4: the variant `FreeContractionOneFunction` is false on `ℙ²`, since the line `L` is free and not principal. -/
theorem not_freeContractionOneFunction [IsAlgClosed k] : ¬ FreeContractionOneFunction k := by
  intro h
  have hL := isFree_smul_planeLine (k := k) 1 zero_le_one
  rw [one_smul] at hL
  exact not_isPrincipal_planeLine (isPrincipal_of_freeContractionOneFunction h
    isProjective_projectivePlane hL)

end FreeContraction

end MinimalModel
