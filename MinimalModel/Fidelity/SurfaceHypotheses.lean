/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Statements.Hypotheses
import MinimalModel.Fidelity.BasepointLowDim
import MinimalModel.Fidelity.BlowDownContraction
import MinimalModel.Fidelity.BlowUpPlaneDivisors
import MinimalModel.Fidelity.IntersectionNumberUnique
import MinimalModel.Fidelity.LcTrivial
import MinimalModel.Fidelity.ProjectivePlaneF2
import MinimalModel.Fidelity.TrivialityAttacks

/-!
# Fidelity: the checks F2 and F3 of the hypotheses H1 and H4 of S5

Check F2 of spec 06.3 asks for an instance of the hypotheses of each statement, and check F3 for a wrong variant that fails. This file does both for the named hypotheses `RegularSurfacePoints` (H1) and `FreeContraction` (H4) of `MinimalModel/Statements/Hypotheses.lean`, on the projective plane `ℙ²` and on its blow-up `F₁` at a point.

* `RegularSurfacePointsAt X` is the conclusion of H1 for one surface `X`, so that H1 says that it holds for each `X` of dimension 2 (`regularSurfacePoints_iff`). A smooth variety is smooth at each point (`NormalVariety.isSmoothAt_of_isSmooth`). So the conclusion holds for a smooth surface on which each divisor is Cartier (`regularSurfacePointsAt_of_isSmooth`).
* F2 for H1: `ℙ²` and `F₁` are smooth of dimension 2, each of their divisors is Cartier, and the conclusion of H1 holds for them (`regularSurfacePointsAt_projectivePlane`, `regularSurfacePointsAt_blowUpPlane`).
* F3 for H1: the variant in which each divisor of a smooth surface is principal, and not only Cartier, is false: the line `L` of `ℙ²` has degree one, and a principal divisor has degree zero (`not_isPrincipal_planeLine`, `not_regularSurfacePointsPrincipal`).
* `FreeContractionAt X L` is the conclusion of H4 for one projective variety `X` and one free divisor `L` (`freeContraction_iff`).
* F2 for H4: let `k` have characteristic zero. The divisor `0` of `ℙ²` is free, and the structure morphism `ℙ² → Spec k` is a contraction for it: it contracts each curve `C`, and `0 · C = 0` (`freeContractionAt_projectivePlane_zero`).
* F2 for H4 with a nonzero `L`: let `k` be algebraically closed of characteristic zero. The line `L` of `ℙ²` given by `X₀ = 0` is free, and the identity of `ℙ²` is a contraction for it. The identity contracts no curve, because a curve is not a closed point. The intersection numbers are unique, and `L · C = deg C` is positive, so `L · C = 0` fails for each curve `C` (`freeContractionAt_projectivePlane_line`).
* F2 for H4 on `F₁`: the divisor `0` of `F₁` is free, and the structure morphism `F₁ → Spec k` is a contraction for it (`freeContractionAt_blowUpPlane_zero`). The structure morphism is the blow-down `F₁ → ℙ²` followed by `ℙ² → Spec k`, and both give isomorphisms of the sections (`isContraction_blowUpPlane_str`).
* F3 for H4: the variant in which the function `φ` that makes `L` principal is chosen before the point `y` of `Y` is false on `ℙ²` with `L` the line. The inverse images of the neighbourhoods cover `ℙ²`, so the variant makes `L` principal on all of `ℙ²` (`isPrincipal_of_freeContractionOneFunction`, `not_freeContractionOneFunction`).

The instance of H4 on `F₁` with `L` the pullback of a line and `f` the blow-down is in `MinimalModel/Fidelity/BlowUpPlaneFreeContraction.lean` (B2c of milestone S5). The F2 check above proves the conclusion of H1 from smoothness. `MinimalModel/Fidelity/SurfacePointsTwoGenerators.lean` shows that the hypothesis of the second part of H1 also holds, at a closed point of `ℙ²` and at a closed point of `F₁`.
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

/-- The structure morphism of a variety contracts each curve, because `Spec k` is a point. -/
theorem isContracted_str {X : NormalVariety k} (C : Curve X) : IsContracted X.str C := by
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    (inferInstance : Subsingleton (pointVariety k).toScheme)
  have h : ∀ x : Spec (CommRingCat.of k), IsClosed ({x} : Set (Spec (CommRingCat.of k))) := fun x => by
    rw [show ({x} : Set (Spec (CommRingCat.of k))) = Set.univ from
      Set.eq_univ_of_forall fun p => Subsingleton.elim p x]
    exact isClosed_univ
  exact h _

/-- F2 for H4 on `ℙ²` with `L` the line `X₀ = 0`: `ℙ²` is projective, `L` is free, and the identity of `ℙ²` is the contraction of `L`. The identity contracts no curve `C`, and `L · C = deg C` is not zero. -/
theorem freeContractionAt_projectivePlane_line [IsAlgClosed k] [CharZero k] :
    IsProjective (projectivePlane k) ∧ IsFree (Finsupp.single (planeLine k 0) (1 : ℤ)) ∧
      FreeContractionAt (projectivePlane k) (Finsupp.single (planeLine k 0) (1 : ℤ)) := by
  have hL := isFree_smul_planeLine (k := k) 1 zero_le_one
  rw [one_smul] at hL
  refine ⟨isProjective_projectivePlane, hL, projectivePlane k, 𝟙 _, Category.id_comp _,
    isContraction_id_projectivePlane, isProjective_projectivePlane, fun C => ?_, fun y => ?_⟩
  · refine ⟨fun h => absurd h C.not_isClosed, fun h => ?_⟩
    have h2 := IsIntersectionNumber.eq_projectivePlane h
      (isIntersectionNumber_projectivePlane (Finsupp.single (planeLine k 0) (1 : ℤ)) C)
    simp only [planeDegree_single, primeDegree_planeLine_zero, Nat.cast_one, one_mul] at h2
    exact absurd h2.symm (planeCurveDegree_pos C).ne'
  · obtain ⟨U, hy, φ, hφ⟩ := hL.1 y
    exact ⟨U, hy, φ, hφ⟩

/-- The structure morphism `F₁ → Spec k` gives isomorphisms of the sections over each open set of `Spec k`. It is the blow-down `F₁ → ℙ²` followed by `ℙ² → Spec k`, and both give isomorphisms of the sections. -/
theorem isIso_app_blowUpPlane_str (U : (Spec (CommRingCat.of k)).Opens) :
    IsIso ((blowUpPlane k).str.app U) := by
  have h1 : IsIso ((P2Str k).app U) := isIso_app_projectivePlane_str U
  have h2 : IsIso ((blowDown k).app (P2Str k ⁻¹ᵁ U)) := isIso_blowDown_app _
  have h3 : IsIso ((blowDown k ≫ P2Str k).app U) := by
    rw [Scheme.Hom.comp_app]
    exact IsIso.comp_isIso' h1 h2
  rw [blowDown_comp_P2Str] at h3
  exact h3

/-- The structure morphism `F₁ → Spec k` is a contraction. -/
theorem isContraction_blowUpPlane_str :
    IsContraction (Z := pointVariety k) (blowUpPlane k).str :=
  ⟨isProjective_blowUpPlane, isIso_app_blowUpPlane_str⟩

/-- F2 for H4 on `F₁` with `L = 0`: `F₁` is projective, `0` is free, and the structure morphism `F₁ → Spec k` is the contraction of `0`. It contracts each curve `C`, and `0 · C = 0`. The divisor `0` is the divisor of `1` on all of `F₁`. -/
theorem freeContractionAt_blowUpPlane_zero [CharZero k] :
    IsProjective (blowUpPlane k) ∧ IsFree (0 : Divisor ℤ (blowUpPlane k)) ∧
      FreeContractionAt (blowUpPlane k) 0 := by
  refine ⟨isProjective_blowUpPlane, isFree_zero, pointVariety k, (blowUpPlane k).str,
    Category.comp_id _, isContraction_blowUpPlane_str, pointVariety_isProjective k,
    fun C => ?_, fun y => ⟨⊤, TopologicalSpace.Opens.mem_top y, 1, isDivOn_zero_one _⟩⟩
  have h := isIntersectionNumber_blowUpPlane (0 : Divisor ℤ (blowUpPlane k)) C (a := 0) (b := 0)
    (by
      simp only [zero_smul, sub_zero]
      exact ⟨1, isDivOn_zero_one _⟩)
  simp only [zero_mul, mul_zero, sub_self, add_zero] at h
  exact ⟨fun _ => h, fun _ => isContracted_str C⟩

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
