/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Fidelity.Point
import MinimalModel.Statements.Foundations
import MinimalModel.Statements.LowDim
import MinimalModel.Surface.HodgeIndex
import MinimalModel.Surface.Sections

/-!
# The Picard number one case

Let `A` be a smooth projective surface over an algebraically closed field `k`, whose space of curve classes `N₁` has dimension one. If `K` is not nef, then `A` is a Mori fibre space over the point `Spec k` (`MinimalModel.PairModel.isMoriFibreSpace_of_finrank_eq_one`). This is the Picard number one case of step E5 of milestone S5. The proof uses the named hypotheses H1 and H6, and Kleiman's criterion H5.

* The structure morphism `X → Spec k` of a projective normal variety is a contraction (`MinimalModel.NormalVariety.isContraction_str`), because the global functions of `X` are the constants. It contracts each curve, because `Spec k` is a point. The proof is the one for the projective plane in `MinimalModel/Fidelity/ProjectivePlaneF2.lean`.
* The cone of curves lies in `N₁`, because `N₁` has finite dimension and so is closed (`MinimalModel.IntersectionData.mem_N₁_of_mem_coneOfCurves`). A divisor that is not negative on the curves is not negative on the cone of curves (`MinimalModel.IntersectionData.nonneg_of_mem_coneOfCurves`).
* Let `N₁` have dimension one, and let `C₀` be a curve with `K · C₀ < 0`. An ample divisor `H` meets each curve positively (H6), so `[C₀] ≠ 0`, and each class of the cone of curves is `c [C₀]` with `c ≥ 0`. So the class of each curve is a positive multiple of `[C₀]`, and `-K` is positive on each nonzero class of the cone. By Kleiman's criterion (H5), `-K` is ample.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace MinimalModel

variable {k : Type u} [Field k]

/-! ## The structure morphism to the point -/

namespace NormalVariety

variable (X : NormalVariety k)

/-- The structure morphism of a projective normal variety over an algebraically closed field gives isomorphisms of the sections over each open set of `Spec k`. The open sets of `Spec k` are `∅` and `Spec k`, and the map `k → Γ(X, 𝒪_X)` is bijective. -/
theorem isIso_app_str [IsAlgClosed k] (hX : IsProjective X) (U : (Spec (CommRingCat.of k)).Opens) :
    IsIso (X.str.app U) := by
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    (inferInstance : Subsingleton (pointVariety k).toScheme)
  by_cases hU : (U : Set (Spec (CommRingCat.of k))).Nonempty
  · have hU' : U = ⊤ := SetLike.coe_injective hU.eq_univ
    subst hU'
    have : IsIso ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.str.appTop) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (X.bijective_toΓ_of_isProjective hX)
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (CommRingCat.of k)).inv X.str.appTop
  · have hU' : U = ⊥ := SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp hU)
    subst hU'
    exact Limits.isIso_of_isTerminal (Spec (CommRingCat.of k)).sheaf.isTerminalOfEmpty
      (X.toScheme.sheaf.isTerminalOfEqEmpty rfl) _

/-- The structure morphism `X → Spec k` of a projective normal variety over an algebraically closed field is a contraction. -/
theorem isContraction_str [IsAlgClosed k] (hX : IsProjective X) :
    IsContraction (Z := pointVariety k) X.str :=
  ⟨hX, X.isIso_app_str hX⟩

/-- The structure morphism `X → Spec k` contracts each curve, because `Spec k` is a point. -/
theorem isContracted_str (C : Curve X) : IsContracted X.str C := by
  have : Subsingleton (Spec (CommRingCat.of k)) :=
    (inferInstance : Subsingleton (pointVariety k).toScheme)
  change IsClosed ({X.str.base C.1} : Set (Spec (CommRingCat.of k)))
  rw [show ({X.str.base C.1} : Set (Spec (CommRingCat.of k))) = Set.univ from
    Set.eq_univ_of_forall fun p => Subsingleton.elim p _]
  exact isClosed_univ

end NormalVariety

/-! ## The cone of curves and `N₁` -/

namespace IntersectionData

variable {X : NormalVariety k} (I : IntersectionData X)

/-- The cone of curves lies in each closed set that contains the classes of the nonnegative combinations of curves. -/
theorem mem_of_mem_coneOfCurves {S : Set (CurveSpace X)} (hS : IsClosed S)
    (h : ∀ z ∈ Submodule.span (Nonneg ℝ) (Set.range I.curveClass), z ∈ S) {z : CurveSpace X}
    (hz : z ∈ I.coneOfCurves) : z ∈ S :=
  closure_minimal (fun y hy => h y hy) hS hz

/-- `N₁` is closed, because it has finite dimension. -/
theorem isClosed_N₁ : IsClosed (I.N₁ : Set (CurveSpace X)) := by
  have : FiniteDimensional ℝ I.N₁ := I.finiteDim
  exact Submodule.closed_of_finiteDimensional _

/-- The cone of curves lies in `N₁`. -/
theorem mem_N₁_of_mem_coneOfCurves {z : CurveSpace X} (hz : z ∈ I.coneOfCurves) : z ∈ I.N₁ := by
  refine I.mem_of_mem_coneOfCurves I.isClosed_N₁ (fun y hy => ?_) hz
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact I.N₁.zero_mem
  | add x y _ _ hx hy => exact I.N₁.add_mem hx hy
  | smul a x _ hx => exact I.N₁.smul_mem (a : ℝ) hx

/-- An `ℝ`-Cartier divisor that is not negative on the curves is not negative on the cone of curves. -/
theorem nonneg_of_mem_coneOfCurves {D : RCartier X} (hD : ∀ C, 0 ≤ I.dot D.1 C)
    {z : CurveSpace X} (hz : z ∈ I.coneOfCurves) : 0 ≤ z D := by
  refine I.mem_of_mem_coneOfCurves (S := {y | 0 ≤ y D})
    (isClosed_le continuous_const (continuous_apply D)) (fun y hy => ?_) hz
  change 0 ≤ y D
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, rfl⟩ := hx
    exact hD C
  | zero => exact le_refl (0 : ℝ)
  | add x y _ _ hx hy => exact add_nonneg hx hy
  | smul a x _ hx => exact mul_nonneg a.2 hx

/-- When `N₁` has dimension one and the class of `C₀` is not zero, each class of `N₁` is a multiple of the class of `C₀`. -/
theorem exists_eq_smul_of_finrank_eq_one (hρ : Module.finrank ℝ I.N₁ = 1) {C₀ : Curve X}
    (h0 : I.curveClass C₀ ≠ 0) {z : CurveSpace X} (hz : z ∈ I.N₁) :
    ∃ c : ℝ, z = c • I.curveClass C₀ := by
  have hv : (⟨I.curveClass C₀, Submodule.subset_span ⟨C₀, rfl⟩⟩ : I.N₁) ≠ 0 := fun h =>
    h0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).mp hρ ⟨z, hz⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end IntersectionData

/-! ## The Picard number one case -/

/-- A Cartier divisor is `ℝ`-Cartier. -/
theorem isRCartier_toReal {X : NormalVariety k} {D : Divisor ℤ X} (hD : IsCartier D) :
    IsRCartier D.toReal :=
  Submodule.subset_span ⟨D, hD, rfl⟩

/-- Let `A` be a smooth projective surface whose space `N₁` of curve classes has dimension one, and let `C₀` be a curve with `K · C₀ < 0`. Then the class of each curve is a positive multiple of the class of `C₀`, and `-K` is positive on each nonzero class of the cone of curves. An ample divisor `H` meets each curve positively (H6), so each class of the cone is `c [C₀]` with `c ≥ 0`. From the named hypotheses H1 and H6. -/
theorem PairModel.curveClass_eq_smul_of_finrank_eq_one [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h6 : IntersectionNumberBasics k) (A : PairModel k)
    (hA : A.IsSmoothSurface) (hρ : Module.finrank ℝ A.I.N₁ = 1) {C₀ : Curve A.X}
    (hC₀ : A.I.dot A.P.KΔ C₀ < 0) :
    (∀ C, ∃ t : ℝ, 0 < t ∧ A.I.curveClass C = t • A.I.curveClass C₀) ∧
      ∀ hD : IsRCartier (-A.P.KΔ), ∀ z ∈ A.I.coneOfCurves, z ≠ 0 → 0 < z ⟨-A.P.KΔ, hD⟩ := by
  obtain ⟨hS, hd, -⟩ := hA
  have hX := A.projective
  have hcart : ∀ D : Divisor ℤ A.X, IsCartier D := (h1 A.X hd).1 hS
  obtain ⟨H, hH⟩ := hX.2
  let HR : RCartier A.X := ⟨H.toReal, isRCartier_toReal (hcart H)⟩
  have hpos : ∀ C, 0 < A.I.curveClass C HR := fun C => hH.dot_pos h6 hX hS hd hcart A.I C
  have h0 : A.I.curveClass C₀ ≠ 0 := fun h => by
    have := hpos C₀
    rw [h] at this
    exact lt_irrefl _ this
  refine ⟨fun C => ?_, fun hD z hz hz0 => ?_⟩
  · obtain ⟨c, hc⟩ := A.I.exists_eq_smul_of_finrank_eq_one hρ h0
      (Submodule.subset_span ⟨C, rfl⟩ : A.I.curveClass C ∈ A.I.N₁)
    refine ⟨c, ?_, hc⟩
    have h := hpos C
    rw [hc, Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_left h (hpos C₀).le
  · obtain ⟨c, rfl⟩ := A.I.exists_eq_smul_of_finrank_eq_one hρ h0
      (A.I.mem_N₁_of_mem_coneOfCurves hz)
    have hn := A.I.nonneg_of_mem_coneOfCurves (D := HR) (fun C => (hpos C).le) hz
    rw [Pi.smul_apply, smul_eq_mul] at hn
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hz0 (zero_smul ℝ _)
    have hc : 0 < c := lt_of_le_of_ne (nonneg_of_mul_nonneg_left hn (hpos C₀)) (Ne.symm hc0)
    have hneg : A.I.curveClass C₀ ⟨-A.P.KΔ, hD⟩ = -A.I.dot A.P.KΔ C₀ := by
      change A.I.dot (-A.P.KΔ) C₀ = _
      rw [← neg_one_smul ℝ A.P.KΔ, A.I.dot_smul (-1) A.P.KΔ A.P.rCartier C₀, neg_one_mul]
    change 0 < c * A.I.curveClass C₀ ⟨-A.P.KΔ, hD⟩
    rw [hneg]
    exact mul_pos hc (neg_pos.mpr hC₀)

/-- The Picard number one case of step E5. Let `A` be a smooth projective surface over an algebraically closed field, whose space `N₁` of curve classes has dimension one, and on which `K` is not nef. Then `A` is a Mori fibre space over the point `Spec k`. The structure morphism is a contraction to a point, the class of each curve is a positive multiple of the class of a curve `C₀` with `K · C₀ < 0`, and `-K` is ample by Kleiman's criterion. From the named hypotheses H1, H5 and H6. -/
theorem PairModel.isMoriFibreSpace_of_finrank_eq_one [IsAlgClosed k]
    (h1 : RegularSurfacePoints k) (h5 : KleimanCriterion k) (h6 : IntersectionNumberBasics k)
    (A : PairModel k) (hA : A.IsSmoothSurface) (hρ : Module.finrank ℝ A.I.N₁ = 1)
    (hK : ¬ IsMinimal A) : IsMoriFibreSpace A := by
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, A.I.dot A.P.KΔ C₀ < 0 := by
    by_contra h
    exact hK fun C => not_lt.mp fun hC => h ⟨C, hC⟩
  obtain ⟨hray, hcone⟩ := A.curveClass_eq_smul_of_finrank_eq_one h1 h6 hA hρ hC₀
  have hD : IsRCartier (-A.P.KΔ) := Submodule.neg_mem _ A.P.rCartier
  have hamp : IsAmple (-A.P.KΔ) := (h5 A.X A.projective A.I _ hD).mpr (hcone hD)
  refine ⟨pointVariety k, A.X.str, Category.comp_id _, A.X.isContraction_str A.projective, ?_,
    ⟨C₀, A.X.isContracted_str C₀, fun C _ => hray C⟩, hamp⟩
  rw [pointVariety_dim, hA.2.1]
  norm_num

end MinimalModel
