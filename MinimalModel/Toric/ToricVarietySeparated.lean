/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Constructors
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import MinimalModel.Toric.InterTensor
import MinimalModel.Toric.ToricVarietyIntegral

/-!
# The toric variety of a fan is separated

Step A7 of the toric variety of a fan, the separatedness, chart by chart. For two cones `σ` and `σ'` of a fan the charts `U_σ` and `U_σ'` meet in the chart `U_{σ ∩ σ'}` of the common face (`MinimalModel.Toric.Fan.range_toricChart_inf`), so `U_σ ×_{X_Σ} U_σ'` is `U_{σ ∩ σ'}`. On it the diagonal of `X_Σ ⟶ Spec k` is the morphism `U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ' = Spec (k[S_σ] ⊗[k] k[S_σ'])` of the map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]`, which is surjective by the separation lemma (`MinimalModel.Toric.Fan.interTensorMap_surjective`). So it is a closed immersion, and as the charts are affine and cover `X_Σ`, the diagonal of `X_Σ ⟶ Spec k` is a closed immersion (Cox, Little and Schenck, Theorem 3.1.5).

## Main results

* `Fan.range_toricChart_inf`: the charts of `σ` and `σ'` meet in the chart of `σ ∩ σ'`.
* `interToProd`, `isClosedImmersion_interToProd`: the morphism `U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ'`, a closed immersion when `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` is surjective.
* `Fan.isSeparated_toricVarietyHom`, `Fan.isSeparated_toricVariety`: the toric variety `X_Σ` is separated over `k`, and is a separated scheme.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [CommRing k]

/-- The morphism `U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ' = Spec (k[S_σ] ⊗[k] k[S_σ'])` of the map
`k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]`. -/
def interToProd (σ σ' : PointedCone ℝ (NR n)) :
    affineToric k (σ ⊓ σ') ⟶ pullback (affineToricHom k σ) (affineToricHom k σ') :=
  Spec.map (CommRingCat.ofHom (interTensorMap k σ σ').toRingHom) ≫
    (pullbackSpecIso k (AddMonoidAlgebra k (dualMonoid σ))
      (AddMonoidAlgebra k (dualMonoid σ'))).inv

/-- The first coordinate of `U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ'` is the morphism of `σ ∩ σ' ≤ σ`. -/
theorem interToProd_fst (σ σ' : PointedCone ℝ (NR n)) :
    interToProd k σ σ' ≫ pullback.fst (affineToricHom k σ) (affineToricHom k σ') =
      affineToricMap k (inf_le_left : σ ⊓ σ' ≤ σ) := by
  show Spec.map (CommRingCat.ofHom (interTensorMap k σ σ').toRingHom) ≫
      (pullbackSpecIso k (AddMonoidAlgebra k (dualMonoid σ))
        (AddMonoidAlgebra k (dualMonoid σ'))).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (dualMonoidMap k (inf_le_left : σ ⊓ σ' ≤ σ)))
  rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
  rw [← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (RingHom.ext fun a => interTensorMap_tmul_one a :
      (interTensorMap k σ σ').toRingHom.comp Algebra.TensorProduct.includeLeftRingHom =
        dualMonoidMap k (inf_le_left : σ ⊓ σ' ≤ σ))

/-- The second coordinate of `U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ'` is the morphism of `σ ∩ σ' ≤ σ'`. -/
theorem interToProd_snd (σ σ' : PointedCone ℝ (NR n)) :
    interToProd k σ σ' ≫ pullback.snd (affineToricHom k σ) (affineToricHom k σ') =
      affineToricMap k (inf_le_right : σ ⊓ σ' ≤ σ') := by
  show Spec.map (CommRingCat.ofHom (interTensorMap k σ σ').toRingHom) ≫
      (pullbackSpecIso k (AddMonoidAlgebra k (dualMonoid σ))
        (AddMonoidAlgebra k (dualMonoid σ'))).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (dualMonoidMap k (inf_le_right : σ ⊓ σ' ≤ σ')))
  rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
  rw [← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (RingHom.ext fun b => interTensorMap_one_tmul b :
      (interTensorMap k σ σ').toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom =
        dualMonoidMap k (inf_le_right : σ ⊓ σ' ≤ σ'))

/-- When `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` is surjective, the morphism
`U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ'` is a closed immersion. -/
theorem isClosedImmersion_interToProd {σ σ' : PointedCone ℝ (NR n)}
    (h : Function.Surjective (interTensorMap k σ σ')) :
    IsClosedImmersion (interToProd k σ σ') := by
  have := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (interTensorMap k σ σ').toRingHom) h
  show IsClosedImmersion (Spec.map (CommRingCat.ofHom (interTensorMap k σ σ').toRingHom) ≫
    (pullbackSpecIso k (AddMonoidAlgebra k (dualMonoid σ))
      (AddMonoidAlgebra k (dualMonoid σ'))).inv)
  infer_instance

namespace Fan

/-- A point of the chart of a face `τ ≤ σ` lands in `X_Σ` where its image in `U_σ` does. -/
theorem toricChart_affineToricMap_apply (F : Fan n) {τ σ : F.Cone} (h : τ.1 ≤ σ.1)
    (y : affineToric k τ.1) : F.toricChart k σ (affineToricMap k h y) = F.toricChart k τ y := by
  rw [← Scheme.Hom.comp_apply, F.affineToricMap_toricChart k h]

/-- **The charts of two cones of a fan meet in the chart of their intersection**, a common
face. -/
theorem range_toricChart_inf (F : Fan n) (σ σ' : F.Cone) :
    Set.range (F.toricChart k (Cone.inf σ σ')) =
      Set.range (F.toricChart k σ) ∩ Set.range (F.toricChart k σ') := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨affineToricMap k (inf_le_left : σ.1 ⊓ σ'.1 ≤ σ.1) y,
        F.toricChart_affineToricMap_apply k (τ := Cone.inf σ σ') (σ := σ) inf_le_left y⟩,
      ⟨affineToricMap k (inf_le_right : σ.1 ⊓ σ'.1 ≤ σ'.1) y,
        F.toricChart_affineToricMap_apply k (τ := Cone.inf σ σ') (σ := σ') inf_le_right y⟩⟩
  · rintro ⟨⟨y, rfl⟩, ⟨y', hy'⟩⟩
    obtain ⟨ρ, h, h', z, rfl, -⟩ := (F.toricChart_eq_toricChart_iff k).mp hy'.symm
    refine ⟨affineToricMap k (le_inf h h' : ρ.1 ≤ σ.1 ⊓ σ'.1) z, ?_⟩
    rw [F.toricChart_affineToricMap_apply k (τ := ρ) (σ := Cone.inf σ σ') (le_inf h h') z,
      F.toricChart_affineToricMap_apply k (τ := ρ) (σ := σ) h z]

/-- The isomorphism `U_{σ ∩ σ'} ≅ U_σ ×_{X_Σ} U_σ'` of two cones of a fan. -/
def interIso (F : Fan n) (σ σ' : F.Cone) :
    affineToric k (σ.1 ⊓ σ'.1) ≅ pullback (F.toricChart k σ) (F.toricChart k σ') :=
  IsOpenImmersion.isoOfRangeEq (F.toricChart k (Cone.inf σ σ'))
    (pullback.fst (F.toricChart k σ) (F.toricChart k σ') ≫ F.toricChart k σ)
    ((F.range_toricChart_inf k σ σ').trans
      (IsOpenImmersion.range_pullback_to_base_of_left _ _).symm)

theorem interIso_hom_fst (F : Fan n) (σ σ' : F.Cone) :
    (F.interIso k σ σ').hom ≫ pullback.fst _ _ =
      affineToricMap k (inf_le_left : σ.1 ⊓ σ'.1 ≤ σ.1) := by
  rw [← cancel_mono (F.toricChart k σ), Category.assoc, interIso,
    IsOpenImmersion.isoOfRangeEq_hom_fac,
    F.affineToricMap_toricChart k (τ := Cone.inf σ σ') (σ := σ) inf_le_left]

theorem interIso_hom_snd (F : Fan n) (σ σ' : F.Cone) :
    (F.interIso k σ σ').hom ≫ pullback.snd _ _ =
      affineToricMap k (inf_le_right : σ.1 ⊓ σ'.1 ≤ σ'.1) := by
  rw [← cancel_mono (F.toricChart k σ'), Category.assoc, ← pullback.condition, interIso,
    IsOpenImmersion.isoOfRangeEq_hom_fac,
    F.affineToricMap_toricChart k (τ := Cone.inf σ σ') (σ := σ') inf_le_right]

/-- On the charts `U_σ` and `U_σ'` of two cones of a fan, the diagonal of `X_Σ ⟶ Spec k` is the
closed immersion `U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ'`. -/
theorem isClosedImmersion_mapDesc (F : Fan n) (σ σ' : F.Cone) :
    IsClosedImmersion
      (pullback.mapDesc (F.toricChart k σ) (F.toricChart k σ') (F.toricVarietyHom k)) := by
  have h₁ := F.toricChart_toricVarietyHom k σ
  have h₂ := F.toricChart_toricVarietyHom k σ'
  have := isClosedImmersion_interToProd k (F.interTensorMap_surjective (k := k) σ.2 σ'.2)
  have e : pullback.mapDesc (F.toricChart k σ) (F.toricChart k σ') (F.toricVarietyHom k) =
      (F.interIso k σ σ').inv ≫ interToProd k σ.1 σ'.1 ≫ (pullback.congrHom h₁ h₂).inv := by
    rw [Iso.eq_inv_comp]
    apply pullback.hom_ext
    · simp [interIso_hom_fst, interToProd_fst]
    · simp [interIso_hom_snd, interToProd_snd]
  rw [e]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
/-- **The toric variety of a fan is separated over `k`**: its diagonal is a closed immersion, as
on the charts `U_σ` and `U_σ'` it is the closed immersion `U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ'`. -/
instance isSeparated_toricVarietyHom (F : Fan n) : IsSeparated (F.toricVarietyHom k) := by
  have := HasAffineProperty.isLocal_affineProperty @IsClosedImmersion
  let 𝒰 := Scheme.IsLocallyDirected.openCover (F.chartFunctor k)
  have : ∀ σ, IsAffine (𝒰.X σ) := fun σ =>
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (AddMonoidAlgebra k (dualMonoid σ.1)))))
  constructor
  refine (HasAffineProperty.diagonal_iff @IsClosedImmersion (f := F.toricVarietyHom k)).mp
    (AffineTargetMorphismProperty.diagonal_of_openCover_source _ 𝒰 fun σ σ' => ?_)
  exact (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion)).mp
    (F.isClosedImmersion_mapDesc k σ σ')

/-- **The toric variety of a fan is a separated scheme.** -/
instance isSeparated_toricVariety (F : Fan n) : (F.toricVariety k).IsSeparated := by
  refine ⟨?_⟩
  rw [← terminal.comp_from (F.toricVarietyHom k)]
  infer_instance

end Fan

end MinimalModel.Toric
