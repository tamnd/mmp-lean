/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.TensorProduct.Maps
import MinimalModel.Toric.FaceLocalization

/-!
# The algebra of the intersection of two cones

The first part of step A7 of the toric variety of a fan, the separatedness. For cones `σ` and `σ'`, the inclusions `S_σ ⊆ S_{σ ∩ σ'}` and `S_σ' ⊆ S_{σ ∩ σ'}` give the map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]`, `a ⊗ b ↦ a b` (`MinimalModel.Toric.interTensorMap`). When `σ ∩ σ'` is a face of both cones, for instance for two cones of a fan, the separation lemma gives `S_{σ ∩ σ'} = S_σ + S_σ'` (`MinimalModel.Toric.dualMonoid_inf_of_isFaceOf`), so each monomial `χ^{m + m'}` of `k[S_{σ ∩ σ'}]`, with `m ∈ S_σ` and `m' ∈ S_σ'`, is the image of `χ^m ⊗ χ^{m'}`, and the map is surjective (Cox, Little and Schenck, Theorem 3.1.5). So the morphism `U_{σ ∩ σ'} ⟶ U_σ ×_k U_σ'` is a closed immersion, and the toric variety `X_Σ` is separated.

## Main results

* `dualMonoidAlgHom`: the map `k[S_σ] → k[S_τ]` of cones `τ ≤ σ`, as a map of `k`-algebras.
* `interTensorMap`: the map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]`.
* `interTensorMap_surjective_of_isFaceOf`, `Fan.interTensorMap_surjective`: it is surjective when `σ ∩ σ'` is a face of `σ` and of `σ'`, in particular for two cones of a fan.
-/

noncomputable section

namespace MinimalModel.Toric

open AddMonoidAlgebra TensorProduct

variable {n : ℕ} (k : Type*) [CommRing k]

/-- The map `k[S_σ] → k[S_τ]` of cones `τ ≤ σ` is the identity on `k`. -/
theorem dualMonoidMap_algebraMap {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) (r : k) :
    dualMonoidMap k h (algebraMap k (AddMonoidAlgebra k (dualMonoid σ)) r) =
      algebraMap k (AddMonoidAlgebra k (dualMonoid τ)) r := by
  simp [dualMonoidMap_single]

/-- The map `k[S_σ] → k[S_τ]` of cones `τ ≤ σ`, as a map of `k`-algebras. -/
def dualMonoidAlgHom {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ) :
    AddMonoidAlgebra k (dualMonoid σ) →ₐ[k] AddMonoidAlgebra k (dualMonoid τ) where
  toRingHom := dualMonoidMap k h
  commutes' := dualMonoidMap_algebraMap k h

@[simp]
theorem dualMonoidAlgHom_apply {σ τ : PointedCone ℝ (NR n)} (h : τ ≤ σ)
    (x : AddMonoidAlgebra k (dualMonoid σ)) : dualMonoidAlgHom k h x = dualMonoidMap k h x :=
  rfl

/-- The map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]`, `a ⊗ b ↦ a b`, of the inclusions
`S_σ ⊆ S_{σ ∩ σ'}` and `S_σ' ⊆ S_{σ ∩ σ'}`. -/
def interTensorMap (σ σ' : PointedCone ℝ (NR n)) :
    AddMonoidAlgebra k (dualMonoid σ) ⊗[k] AddMonoidAlgebra k (dualMonoid σ') →ₐ[k]
      AddMonoidAlgebra k (dualMonoid (σ ⊓ σ')) :=
  Algebra.TensorProduct.productMap (dualMonoidAlgHom k inf_le_left)
    (dualMonoidAlgHom k inf_le_right)

variable {k}

@[simp]
theorem interTensorMap_tmul {σ σ' : PointedCone ℝ (NR n)} (a : AddMonoidAlgebra k (dualMonoid σ))
    (b : AddMonoidAlgebra k (dualMonoid σ')) :
    interTensorMap k σ σ' (a ⊗ₜ b) =
      dualMonoidMap k inf_le_left a * dualMonoidMap k inf_le_right b :=
  rfl

/-- On the left factor, the map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` is the map of `σ ∩ σ' ≤ σ`. -/
theorem interTensorMap_tmul_one {σ σ' : PointedCone ℝ (NR n)}
    (a : AddMonoidAlgebra k (dualMonoid σ)) :
    interTensorMap k σ σ' (a ⊗ₜ 1) = dualMonoidMap k inf_le_left a := by
  rw [interTensorMap_tmul, map_one, mul_one]

/-- On the right factor, the map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` is the map of
`σ ∩ σ' ≤ σ'`. -/
theorem interTensorMap_one_tmul {σ σ' : PointedCone ℝ (NR n)}
    (b : AddMonoidAlgebra k (dualMonoid σ')) :
    interTensorMap k σ σ' (1 ⊗ₜ b) = dualMonoidMap k inf_le_right b := by
  rw [interTensorMap_tmul, map_one, one_mul]

/-- When `S_{σ ∩ σ'} = S_σ + S_σ'`, the map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` is surjective:
the monomial `χ^{m + m'}` is the image of `χ^m ⊗ χ^{m'}`. -/
theorem interTensorMap_surjective_of_eq_sup {σ σ' : PointedCone ℝ (NR n)}
    (h : dualMonoid (σ ⊓ σ') = dualMonoid σ ⊔ dualMonoid σ') :
    Function.Surjective (interTensorMap k σ σ') := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | single p r =>
    obtain ⟨p, hp⟩ := p
    have hp' : p ∈ dualMonoid σ ⊔ dualMonoid σ' := by
      rw [← h]
      exact hp
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubmonoid.mem_sup.mp hp'
    refine ⟨single (⟨y, hy⟩ : dualMonoid σ) r ⊗ₜ single (⟨z, hz⟩ : dualMonoid σ') (1 : k), ?_⟩
    rw [interTensorMap_tmul, dualMonoidMap_single, dualMonoidMap_single, single_mul_single,
      mul_one]
    first
      | rfl
      | (congr 1; ext; simp)

/-- **The map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` is surjective** for rational polyhedral cones
`σ` and `σ'` that meet in a face of each, by the separation lemma. -/
theorem interTensorMap_surjective_of_isFaceOf {σ σ' : PointedCone ℝ (NR n)}
    (hσ : IsRationalPolyhedral σ) (hσ' : IsRationalPolyhedral σ') (h : (σ ⊓ σ').IsFaceOf σ)
    (h' : (σ ⊓ σ').IsFaceOf σ') : Function.Surjective (interTensorMap k σ σ') :=
  interTensorMap_surjective_of_eq_sup (dualMonoid_inf_of_isFaceOf hσ hσ' h h')

/-- **For two cones of a fan, the map `k[S_σ] ⊗[k] k[S_σ'] → k[S_{σ ∩ σ'}]` is surjective.** -/
theorem Fan.interTensorMap_surjective (F : Fan n) {σ σ' : PointedCone ℝ (NR n)}
    (hσ : σ ∈ F.cones) (hσ' : σ' ∈ F.cones) : Function.Surjective (interTensorMap k σ σ') :=
  interTensorMap_surjective_of_eq_sup (F.dualMonoid_inf hσ hσ')

end MinimalModel.Toric
