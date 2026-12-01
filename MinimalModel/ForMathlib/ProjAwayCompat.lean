/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Two points of `Proj` given in two charts

Let `A` be an `ℕ`-graded ring and let `f` and `g` be two elements of degree one. A ring hom `α : A_(f) → R` gives a morphism `Spec R ⟶ Proj A` through the chart `D₊(f)`, and a ring hom `β : A_(g) → R` gives one through `D₊(g)`. This file shows that the two morphisms agree when `α (a / fⁿ) = β (a / gⁿ) α (g / f)ⁿ` for each `a` of degree `n` (`AlgebraicGeometry.Proj.specMap_awayι_eq`). The case `a = f` shows that `α (g / f)` is a unit, so this is not a hypothesis.

This is the criterion used to glue a morphism to `Proj A` from pieces given in different charts. The file also shows that a graded map commutes with the maps from the degree zero parts to the charts (`HomogeneousLocalization.Away.map_fromZeroRingHom`).
-/

universe u

open CategoryTheory HomogeneousLocalization

namespace HomogeneousLocalization.Away

/-- A graded map `g` commutes with the maps from the degree zero parts to the charts at `f` and `g f`. -/
theorem map_fromZeroRingHom {ι A B σ τ : Type*} [CommRing A] [CommRing B] [SetLike σ A]
    [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B] [DecidableEq ι] [AddCommMonoid ι]
    {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ] (g : 𝒜 →+*ᵍ ℬ) (f : A) (a : 𝒜 0) :
    Away.map g f (fromZeroRingHom 𝒜 _ a) = fromZeroRingHom ℬ _ ⟨g a, g.map_mem a.2⟩ := by
  apply val_injective
  change Localization.mk (g a) ⟨g ((1 : 𝒜 0) : A), _⟩ =
    Localization.mk (g a) ⟨((1 : ℬ 0) : B), _⟩
  congr 1
  exact Subtype.ext (by simp)

end HomogeneousLocalization.Away

namespace AlgebraicGeometry.Proj

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Let `f` and `g` be of degree one, and let `α : A_(f) → R` and `β : A_(g) → R` be two ring homs with `α (a / fⁿ) = β (a / gⁿ) α (g / f)ⁿ` for each `a` of degree `n`. Then the two morphisms `Spec R ⟶ Proj A` through the charts `D₊(f)` and `D₊(g)` agree. -/
theorem specMap_awayι_eq {R : CommRingCat.{u}} {f g : A} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (α : Away 𝒜 f →+* R) (β : Away 𝒜 g →+* R)
    (h : ∀ (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • 1)), α (Away.mk 𝒜 hf n a ha) =
      β (Away.mk 𝒜 hg n a ha) * α (Away.mk 𝒜 hf 1 g (by simpa using hg)) ^ n) :
    Spec.map (CommRingCat.ofHom α) ≫ awayι 𝒜 f hf one_pos =
      Spec.map (CommRingCat.ofHom β) ≫ awayι 𝒜 g hg one_pos := by
  have hX : f * g = f * g := rfl
  let L := awayMap 𝒜 hg hX
  let L' := awayMap 𝒜 hf (mul_comm f g)
  let := L.toAlgebra
  have := Away.isLocalization_mul hf hg hX one_ne_zero
  have ht : Away.isLocalizationElem hf hg = Away.mk 𝒜 hf 1 g (by simpa using hg) := by
    apply val_injective
    simp
  have hu : IsUnit (α (Away.isLocalizationElem hf hg)) := by
    rw [ht]
    refine IsUnit.of_mul_eq_one (β (Away.mk 𝒜 hg 1 f (by simpa using hf))) ?_
    have h1 := h 1 f (by simpa using hf)
    have hff : Away.mk 𝒜 hf 1 f (by simpa using hf) = 1 := by
      apply val_injective
      simp
    rw [hff, map_one, pow_one] at h1
    rw [mul_comm, ← h1]
  let γ := IsLocalization.Away.lift (S := Away 𝒜 (f * g)) _ hu
  have hγ : ∀ y, γ (L y) = α y := IsLocalization.Away.lift_eq _ hu
  have hβγ : β = γ.comp L' := by
    refine RingHom.ext fun y => ?_
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hg y
    have hL : L (Away.mk 𝒜 hf n a ha) =
        L' (Away.mk 𝒜 hg n a ha) * L (Away.mk 𝒜 hf 1 g (by simpa using hg)) ^ n := by
      apply val_injective
      simp only [L, L', val_mul, val_pow, awayMap_mk, Away.val_mk, Localization.mk_pow,
        Localization.mk_mul]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, OneMemClass.coe_one]; ring⟩
    have e := congrArg γ hL
    rw [hγ, map_mul, map_pow, hγ, h, ← ht] at e
    exact ((hu.pow n).mul_left_inj).mp e
  have e1 : Spec.map (CommRingCat.ofHom α) ≫ awayι 𝒜 f hf one_pos =
      Spec.map (CommRingCat.ofHom γ) ≫ awayι 𝒜 (f * g) (SetLike.mul_mem_graded hf hg)
        (by norm_num) := by
    rw [← SpecMap_awayMap_awayι 𝒜 (f_deg := hf) (hm := one_pos) (g_deg := hg) (hx := hX),
      ← Category.assoc, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun y => (hγ y).symm)
  have e2 : Spec.map (CommRingCat.ofHom β) ≫ awayι 𝒜 g hg one_pos =
      Spec.map (CommRingCat.ofHom γ) ≫ awayι 𝒜 (f * g) (SetLike.mul_mem_graded hf hg)
        (by norm_num) := by
    rw [← SpecMap_awayMap_awayι 𝒜 (f_deg := hg) (hm := one_pos) (g_deg := hf)
      (hx := mul_comm f g), ← Category.assoc, ← Spec.map_comp, hβγ]
    rfl
  rw [e1, e2]

end AlgebraicGeometry.Proj
