/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Tactic.Module

/-!
# Derivations of a fraction field and alternating maps of two vectors

This file gives three general facts.

* Let `A → K` be formally étale, for example a localization. Then each derivation `d` of `A` extends to a derivation of `K` (`Derivation.extendOfFormallyEtale`), with `d (a) = d a` for `a : A` (`Derivation.extendOfFormallyEtale_algebraMap`).
* Let `S` be a localization of `A`, with maps `A → S → K`. A derivation of `K` that sends the image of `A` into the image of `A` also sends the image of `S` into the image of `S` (`Derivation.map_mem_range_of_isLocalization`). The proof uses the rule for the derivative of a quotient.
* An alternating map `f` of two vectors has `f (a x + b y, c x + d y) = (a d - b c) f (x, y)` (`AlternatingMap.map_vecCons_two`).

These are general facts that are not in Mathlib. They can go upstream.
-/

namespace Derivation

variable {R A K : Type*} [CommRing R] [CommRing A] [CommRing K] [Algebra R A] [Algebra R K]
  [Algebra A K] [IsScalarTower R A K]

section FormallyEtale

variable [Algebra.FormallyEtale A K]

/-- Let `A → K` be formally étale. The extension of a derivation `d` of `A` to `K`. It is the map `Ω[K⁄R] ≅ K ⊗[A] Ω[A⁄R] → K ⊗[A] A ≅ K` given by `d`, composed with `D : K → Ω[K⁄R]`. -/
noncomputable def extendOfFormallyEtale (d : Derivation R A A) : Derivation R K K :=
  ((TensorProduct.AlgebraTensorModule.rid A K K).toLinearMap ∘ₗ
    (LinearMap.baseChange K d.liftKaehlerDifferential) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A K).symm.toLinearMap).compDer
    (KaehlerDifferential.D R K)

/-- The extension of `d` to `K` agrees with `d` on `A`. -/
theorem extendOfFormallyEtale_algebraMap (d : Derivation R A A) (a : A) :
    d.extendOfFormallyEtale (algebraMap A K a) = algebraMap A K (d a) := by
  simp [extendOfFormallyEtale, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def]

end FormallyEtale

omit [Algebra R A] [IsScalarTower R A K] in
/-- Let `S` be a localization of `A`, with maps `A → S → K`. Let `δ` be a derivation of `K` that sends the image of `A` into the image of `A`. Then `δ` sends the image of `S` into the image of `S`. -/
theorem map_mem_range_of_isLocalization {S : Type*} [CommRing S] [Algebra A S] [Algebra S K]
    [IsScalarTower A S K] (M : Submonoid A) [IsLocalization M S] (δ : Derivation R K K)
    (hδ : ∀ a : A, δ (algebraMap A K a) ∈ (algebraMap A K).range) {y : K}
    (hy : y ∈ (algebraMap S K).range) : δ y ∈ (algebraMap S K).range := by
  have hA : ∀ a : A, δ (algebraMap A K a) ∈ (algebraMap S K).range := fun a => by
    obtain ⟨b, hb⟩ := hδ a
    exact ⟨algebraMap A S b, by rw [← IsScalarTower.algebraMap_apply, hb]⟩
  obtain ⟨s, rfl⟩ := hy
  obtain ⟨⟨a, m⟩, hx⟩ := IsLocalization.surj M s
  obtain ⟨u, hu⟩ := IsLocalization.map_units S m
  have hx' : algebraMap S K s * algebraMap A K m = algebraMap A K a := by
    rw [IsScalarTower.algebraMap_apply A S K m, IsScalarTower.algebraMap_apply A S K a, ← map_mul, hx]
  have hl := congrArg δ hx'
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  have hinv : algebraMap S K ↑u⁻¹ * algebraMap A K m = 1 := by
    rw [IsScalarTower.algebraMap_apply A S K m, ← hu, ← map_mul, Units.inv_mul, map_one]
  have hy : δ (algebraMap S K s) = algebraMap S K ↑u⁻¹ *
      (δ (algebraMap A K a) - algebraMap S K s * δ (algebraMap A K m)) := by
    rw [← hl, add_sub_cancel_left, ← mul_assoc, hinv, one_mul]
  rw [hy]
  exact Subring.mul_mem (algebraMap S K).range ⟨_, rfl⟩
    (Subring.sub_mem _ (hA a) (Subring.mul_mem _ ⟨s, rfl⟩ (hA m)))

end Derivation

namespace AlternatingMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An alternating map `f` of two vectors has `f (a x + b y, c x + d y) = (a d - b c) f (x, y)`. -/
theorem map_vecCons_two (f : M [⋀^Fin 2]→ₗ[R] N) (a b c d : R) (x y : M) :
    f ![a • x + b • y, c • x + d • y] = (a * d - b * c) • f ![x, y] := by
  have h0 : ∀ u v w : M, ∀ r s : R, f ![r • v + s • w, u] = r • f ![v, u] + s • f ![w, u] :=
    fun u v w r s => by rw [map_vecCons_add, map_vecCons_smul, map_vecCons_smul]
  have h1 : ∀ u v w : M, ∀ r s : R, f ![u, r • v + s • w] = r • f ![u, v] + s • f ![u, w] :=
    fun u v w r s => by
      change f.curryLeft u ![r • v + s • w] = r • f.curryLeft u ![v] + s • f.curryLeft u ![w]
      rw [map_vecCons_add, map_vecCons_smul, map_vecCons_smul]
  have hxx : f ![x, x] = 0 := f.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hyy : f ![y, y] = 0 := f.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hyx : f ![y, x] = -f ![x, y] := by
    have h := f.map_swap ![x, y] (i := 0) (j := 1) (by decide)
    have hv : ![x, y] ∘ Equiv.swap 0 1 = ![y, x] := by
      funext i
      fin_cases i <;> rfl
    rwa [hv] at h
  rw [h0, h1, h1, hxx, hyy, hyx]
  module

end AlternatingMap
