/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Properties
import MinimalModel.Toric.ToricVariety

/-!
# The toric variety of a fan is an integral scheme of finite type

Step A6 of the toric variety of a fan, continued. The structure morphisms `U_σ ⟶ Spec k` of the charts, from `k ⊆ k[S_σ]`, agree on faces, so they glue to the structure morphism `X_Σ ⟶ Spec k` (`MinimalModel.Toric.Fan.toricVarietyHom`). By Gordan's lemma each `k[S_σ]` is a finitely generated `k`-algebra, so `X_Σ` is locally of finite type over `k`. Over a domain `k` each chart is integral, as `k[S_σ]` is a domain. The chart of the zero cone, the torus `T_N = Spec k[M]`, is a nonempty open subset of each chart, so it is dense in each chart and hence in `X_Σ` (Cox, Little and Schenck, Theorem 3.1.5). So `X_Σ` is irreducible, and it is reduced as each chart is, so `X_Σ` is integral.

## Main results

* `Fan.toricVarietyHom`: the structure morphism `X_Σ ⟶ Spec k`, locally of finite type (`Fan.locallyOfFiniteType_toricVarietyHom`).
* `Fan.dense_range_toricChart_torusCone`: the torus `T_N`, the chart of the zero cone, is dense in `X_Σ`.
* `Fan.isReduced_toricVariety`, `Fan.irreducibleSpace_toricVariety`, `Fan.isIntegral_toricVariety`: over a domain, `X_Σ` is reduced, and for a fan with a cone it is irreducible and integral.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [CommRing k]

/-- The inclusion `k ⊆ k[S_σ] ⊆ k[S_τ]` for cones `τ ≤ σ` is the inclusion `k ⊆ k[S_τ]`. -/
theorem dualMonoidMap_comp_algebraMap {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) :
    (dualMonoidMap k h).comp (algebraMap k (AddMonoidAlgebra k (dualMonoid σ))) =
      algebraMap k (AddMonoidAlgebra k (dualMonoid τ)) :=
  RingHom.ext fun r => by simp [dualMonoidMap_single]

/-- The structure morphism `U_σ ⟶ Spec k` of the affine toric variety of a cone. -/
def affineToricHom (σ : PointedCone ℝ (NR n)) : affineToric k σ ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualMonoid σ))))

/-- The morphism `U_τ ⟶ U_σ` of cones `τ ≤ σ` is a morphism over `Spec k`. -/
theorem affineToricMap_affineToricHom {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) :
    affineToricMap k h ≫ affineToricHom k σ = affineToricHom k τ := by
  have e := Spec.map_comp (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualMonoid σ))))
    (CommRingCat.ofHom (dualMonoidMap k h))
  rw [← CommRingCat.ofHom_comp, dualMonoidMap_comp_algebraMap] at e
  exact e.symm

/-- For a rational polyhedral cone `σ`, the affine toric variety `U_σ` is of finite type over `k`,
by Gordan's lemma. -/
theorem locallyOfFiniteType_affineToricHom {σ : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) : LocallyOfFiniteType (affineToricHom k σ) :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (dualMonoid σ))))).mpr
    (RingHom.finiteType_algebraMap.mpr (hσ.finiteType_dualMonoid k))

/-- Over a domain, the affine toric variety `U_σ = Spec k[S_σ]` is integral. -/
instance isIntegral_affineToric [IsDomain k] (σ : PointedCone ℝ (NR n)) :
    IsIntegral (affineToric k σ) :=
  inferInstanceAs (IsIntegral (Spec _))

namespace Fan

/-- The structure morphisms `U_σ ⟶ Spec k` of the charts of a fan, as a cocone on the charts. -/
def chartCocone (F : Fan n) : Cocone (F.chartFunctor k) where
  pt := Spec (CommRingCat.of k)
  ι :=
    { app σ := affineToricHom k σ.1
      naturality _ _ f := by
        simp only [Functor.const_obj_obj, Functor.const_obj_map]
        exact affineToricMap_affineToricHom k (Subtype.coe_le_coe.mpr (leOfHom f)) }

/-- **The structure morphism `X_Σ ⟶ Spec k`** of the toric variety of a fan, glued from the
structure morphisms of the charts. -/
def toricVarietyHom (F : Fan n) : F.toricVariety k ⟶ Spec (CommRingCat.of k) :=
  colimit.desc (F.chartFunctor k) (F.chartCocone k)

/-- On the chart `U_σ`, the structure morphism of `X_Σ` is the structure morphism of `U_σ`. -/
theorem toricChart_toricVarietyHom (F : Fan n) (σ : F.Cone) :
    F.toricChart k σ ≫ F.toricVarietyHom k = affineToricHom k σ.1 :=
  colimit.ι_desc (F.chartCocone k) σ

set_option backward.isDefEq.respectTransparency.types false in
/-- **The toric variety of a fan is locally of finite type over `k`**, as each chart is, by
Gordan's lemma. -/
instance locallyOfFiniteType_toricVarietyHom (F : Fan n) :
    LocallyOfFiniteType (F.toricVarietyHom k) := by
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType)
    (Scheme.IsLocallyDirected.openCover (F.chartFunctor k)) fun σ => ?_
  change LocallyOfFiniteType (F.toricChart k σ ≫ F.toricVarietyHom k)
  rw [toricChart_toricVarietyHom]
  exact locallyOfFiniteType_affineToricHom k (F.rational σ.1 σ.2)

/-- The zero cone of a fan with a cone. Its chart is the torus `T_N = Spec k[M]`. -/
abbrev torusCone (F : Fan n) (hF : F.cones.Nonempty) : F.Cone :=
  ⟨⊥, F.bot_mem hF.some_mem⟩

variable [IsDomain k]

/-- Over a domain, each chart `U_σ` of a fan lies in the closure of the torus `T_N`: the torus is
a nonempty open subset of the irreducible space `U_σ`. -/
theorem range_toricChart_subset_closure (F : Fan n) (hF : F.cones.Nonempty) (σ : F.Cone) :
    Set.range (F.toricChart k σ) ⊆ closure (Set.range (F.toricChart k (F.torusCone hF))) := by
  rintro _ ⟨y, rfl⟩
  have hle : (F.torusCone hF).1 ≤ σ.1 := bot_le
  have : IsOpenImmersion (affineToricMap k hle) := isOpenImmersion_affineToricMap k
    (F.rational σ.1 σ.2) (bot_isFaceOf (F.stronglyConvex σ.1 σ.2)) hle
  have hd : Dense (Set.range (affineToricMap k hle)) :=
    (affineToricMap k hle).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  refine closure_mono ?_
    (image_closure_subset_closure_image (F.toricChart k σ).continuous ⟨y, hd y, rfl⟩)
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨z, by rw [← F.affineToricMap_toricChart k hle, Scheme.Hom.comp_apply]⟩

/-- **The torus `T_N` is dense in the toric variety `X_Σ`** of a fan with a cone, over a
domain. -/
theorem dense_range_toricChart_torusCone (F : Fan n) (hF : F.cones.Nonempty) :
    Dense (Set.range (F.toricChart k (F.torusCone hF))) := fun x => by
  obtain ⟨σ, y, rfl⟩ := F.exists_toricChart_eq k x
  exact F.range_toricChart_subset_closure k hF σ ⟨y, rfl⟩

/-- Over a domain, the toric variety of a fan with a cone is irreducible: it is the closure of
the irreducible torus. -/
theorem irreducibleSpace_toricVariety (F : Fan n) (hF : F.cones.Nonempty) :
    IrreducibleSpace (F.toricVariety k) := by
  rw [irreducibleSpace_def, Set.top_eq_univ,
    ← (F.dense_range_toricChart_torusCone k hF).closure_eq]
  refine IsIrreducible.closure ?_
  rw [← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _
    (F.toricChart k (F.torusCone hF)).continuous.continuousOn

/-- Over a domain, the toric variety of a fan is reduced, as each chart is. -/
instance isReduced_toricVariety (F : Fan n) : IsReduced (F.toricVariety k) :=
  have : ∀ σ, IsReduced ((Scheme.IsLocallyDirected.openCover (F.chartFunctor k)).X σ) :=
    fun σ => inferInstanceAs (IsReduced (affineToric k σ.1))
  IsReduced.of_openCover _ (Scheme.IsLocallyDirected.openCover (F.chartFunctor k))

/-- **The toric variety of a fan with a cone is integral** over a domain `k`. -/
theorem isIntegral_toricVariety (F : Fan n) (hF : F.cones.Nonempty) :
    IsIntegral (F.toricVariety k) :=
  have := F.irreducibleSpace_toricVariety k hF
  isIntegral_of_irreducibleSpace_of_isReduced _

end Fan

end MinimalModel.Toric
