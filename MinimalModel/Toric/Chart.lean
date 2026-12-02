/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.OpenImmersion
import MinimalModel.Toric.FaceLocalization

/-!
# The charts of a toric variety

Step A5 of the toric variety of a fan, the charts. The affine toric variety of a cone `σ` is `U_σ = Spec k[S_σ]` (`affineToric`). For cones `τ ≤ σ` the inclusion `S_σ ⊆ S_τ` gives a morphism `U_τ ⟶ U_σ` (`affineToricMap`). When `τ` is a face of a rational polyhedral cone `σ`, this morphism is an open immersion onto the principal open subset `D(χ^m)` of `U_σ`, for `m ∈ S_σ` with `τ = σ ∩ m^⊥` (Cox, Little and Schenck, Proposition 1.3.16). For a fan `Σ` the charts form a functor from the cones of `Σ`, ordered by inclusion, to schemes (`Fan.chartFunctor`), and all its maps are open immersions. The toric variety `X_Σ` is the colimit of this functor.

## Main results

* `dualMonoidMap_refl`, `dualMonoidMap_comp`: the maps `k[S_σ] → k[S_τ]` of step A4 form a functor.
* `opensRange_affineToricMap`: for `m ∈ S_σ` and `τ = σ ∩ m^⊥`, the image of `U_τ` in `U_σ` is `D(χ^m)`.
* `isOpenImmersion_affineToricMap`: for a face `τ` of `σ`, `U_τ ⟶ U_σ` is an open immersion.
* `Fan.chartFunctor`: the functor `σ ↦ U_σ` on the cones of a fan, with open immersions as maps (`Fan.isOpenImmersion_chartFunctor_map`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ}

section Semiring

variable (k : Type*) [CommSemiring k]

theorem dualMonoidMap_refl (σ : PointedCone ℝ (NR n)) :
    dualMonoidMap k (le_refl σ) = RingHom.id _ := by
  rw [dualMonoidMap, ← mapDomainRingHom_id]
  rfl

theorem dualMonoidMap_comp {σ τ ρ : PointedCone ℝ (NR n)} (h₁ : ρ ≤ τ) (h₂ : τ ≤ σ) :
    (dualMonoidMap k h₁).comp (dualMonoidMap k h₂) = dualMonoidMap k (h₁.trans h₂) := by
  rw [dualMonoidMap, dualMonoidMap, ← mapDomainRingHom_comp]
  rfl

end Semiring

variable (k : Type u) [CommRing k]

/-- The affine toric variety `U_σ = Spec k[S_σ]` of a cone `σ`. -/
def affineToric (σ : PointedCone ℝ (NR n)) : Scheme.{u} :=
  Spec (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ)))

/-- The morphism `U_τ ⟶ U_σ` for cones `τ ≤ σ`, from the inclusion `S_σ ⊆ S_τ`. -/
def affineToricMap {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) : affineToric k τ ⟶ affineToric k σ :=
  Spec.map (CommRingCat.ofHom (dualMonoidMap k h))

theorem affineToricMap_refl (σ : PointedCone ℝ (NR n)) :
    affineToricMap k (le_refl σ) = 𝟙 (affineToric k σ) := by
  rw [affineToricMap, dualMonoidMap_refl, CommRingCat.ofHom_id, Spec.map_id]
  rfl

theorem affineToricMap_comp {σ τ ρ : PointedCone ℝ (NR n)} (h₁ : ρ ≤ τ) (h₂ : τ ≤ σ) :
    affineToricMap k h₁ ≫ affineToricMap k h₂ = affineToricMap k (h₁.trans h₂) := by
  have e := Spec.map_comp (CommRingCat.ofHom (dualMonoidMap k h₂))
    (CommRingCat.ofHom (dualMonoidMap k h₁))
  rw [← CommRingCat.ofHom_comp, dualMonoidMap_comp] at e
  exact e.symm

/-- For `m ∈ S_σ` and `τ = σ ∩ m^⊥`, the image of `U_τ` in `U_σ` is the principal open subset
`D(χ^m)`. -/
theorem opensRange_affineToricMap {σ τ : PointedCone ℝ (NR n)} (hσ : IsRationalPolyhedral σ)
    {m : Fin n → ℤ} (hm : m ∈ dualMonoid σ) (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ pairing m u = 0)
    (hle : τ ≤ σ) :
    Set.range (affineToricMap k hle) =
      (PrimeSpectrum.basicOpen (single (⟨m, hm⟩ : dualMonoid σ) (1 : k)) :
        Set (PrimeSpectrum (AddMonoidAlgebra k (dualMonoid σ)))) := by
  let _ : Algebra (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (dualMonoid τ)) :=
    (dualMonoidMap k hle).toAlgebra
  have := isLocalization_away_of_eq_inf_ker k hσ hm hτ hle rfl
  exact PrimeSpectrum.localization_away_comap_range (AddMonoidAlgebra k (dualMonoid τ)) _

/-- For `m ∈ S_σ` and `τ = σ ∩ m^⊥`, the morphism `U_τ ⟶ U_σ` is an open immersion. -/
theorem isOpenImmersion_affineToricMap_of_eq_inf_ker {σ τ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) {m : Fin n → ℤ} (hm : m ∈ dualMonoid σ)
    (hτ : ∀ u, u ∈ τ ↔ u ∈ σ ∧ pairing m u = 0) (hle : τ ≤ σ) :
    IsOpenImmersion (affineToricMap k hle) := by
  let _ : Algebra (AddMonoidAlgebra k (dualMonoid σ)) (AddMonoidAlgebra k (dualMonoid τ)) :=
    (dualMonoidMap k hle).toAlgebra
  have := isLocalization_away_of_eq_inf_ker k hσ hm hτ hle rfl
  exact IsOpenImmersion.of_isLocalization (single (⟨m, hm⟩ : dualMonoid σ) (1 : k))

/-- **The charts of a face are open.** For a face `τ` of a rational polyhedral cone `σ`, the
morphism `U_τ ⟶ U_σ` is an open immersion (Cox, Little and Schenck, Proposition 1.3.16). -/
theorem isOpenImmersion_affineToricMap {σ τ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (hτ : τ.IsFaceOf σ) (hle : τ ≤ σ) :
    IsOpenImmersion (affineToricMap k hle) := by
  obtain ⟨m, hm, h, -⟩ := exists_dualMonoid_eq_sup_of_isFaceOf hσ hτ
  exact isOpenImmersion_affineToricMap_of_eq_inf_ker k hσ hm h hle

namespace Fan

/-- A cone of a fan contained in another cone of the fan is a face of it. -/
theorem isFaceOf_of_le_of_mem (F : Fan n) {σ τ : PointedCone ℝ (NR n)} (hσ : σ ∈ F.cones)
    (hτ : τ ∈ F.cones) (h : τ ≤ σ) : τ.IsFaceOf σ := by
  have := F.inter_face σ hσ τ hτ
  rwa [inf_eq_right.mpr h] at this

/-- The cones of a fan, ordered by inclusion. -/
abbrev Cone (F : Fan n) : Type := {σ : PointedCone ℝ (NR n) // σ ∈ F.cones}

/-- The charts `σ ↦ U_σ = Spec k[S_σ]` of the toric variety of a fan, as a functor from the cones
of the fan, ordered by inclusion. -/
def chartFunctor (F : Fan n) : F.Cone ⥤ Scheme.{u} where
  obj σ := affineToric k σ.1
  map f := affineToricMap k (Subtype.coe_le_coe.mpr (leOfHom f))
  map_id σ := affineToricMap_refl k σ.1
  map_comp _ _ := (affineToricMap_comp k _ _).symm

theorem chartFunctor_obj (F : Fan n) (σ : F.Cone) : (F.chartFunctor k).obj σ = affineToric k σ.1 :=
  rfl

theorem chartFunctor_map (F : Fan n) {σ τ : F.Cone} (f : τ ⟶ σ) :
    (F.chartFunctor k).map f = affineToricMap k (Subtype.coe_le_coe.mpr (leOfHom f)) :=
  rfl

/-- The maps of the chart functor of a fan are open immersions. -/
instance isOpenImmersion_chartFunctor_map (F : Fan n) {σ τ : F.Cone} (f : τ ⟶ σ) :
    IsOpenImmersion ((F.chartFunctor k).map f) :=
  isOpenImmersion_affineToricMap k (F.rational σ.1 σ.2)
    (F.isFaceOf_of_le_of_mem σ.2 τ.2 (Subtype.coe_le_coe.mpr (leOfHom f))) _

end Fan

end MinimalModel.Toric
