/-
Copyright (c) 2026 The mmp authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import MinimalModel.Toric.RayOrder

/-!
# The characters of the torus as rational functions on `X_Σ`

The fifth part of step C1 of milestone S6. Each lattice point `m ∈ M` gives the character `χ^m` of
the torus `T_N = Spec k[M]`, the chart of the zero cone. The torus chart is an open immersion into
the integral scheme `X_Σ`, so `χ^m` is a rational function on `X_Σ` (`Fan.character`). For a ray `ρ`
and `m ∈ S_ρ`, it is the character `χ^m` of the chart `U_ρ` (`Fan.rayChar_eq_character`), since
the torus chart factors through `U_ρ`. The characters are multiplicative, so the order of `χ^m`
along `D_ρ` is `⟨m, u_ρ⟩` for each `m ∈ M` (`Fan.ordAt_character`), as in Cox, Little and Schenck,
Proposition 4.1.1: write `m = (m + N m₀) - N m₀` with `m + N m₀` and `N m₀` in `S_ρ`.

## Main results

* `Fan.character`: the character `χ^m ∈ k(X_Σ)` of `m ∈ M`.
* `Fan.character_add`, `Fan.character_ne_zero`: `χ^{m + m'} = χ^m χ^{m'}` and `χ^m ≠ 0`.
* `Fan.rayChar_eq_character`: for `m ∈ S_ρ` it is the character of the chart `U_ρ`.
* `Fan.ordAt_character`: `ord_{D_ρ} χ^m = ⟨m, u_ρ⟩` for each `m ∈ M`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AddMonoidAlgebra

namespace MinimalModel.Toric

variable {n : ℕ} (k : Type u) [Field k]

/-- Each lattice point lies in the dual monoid `S_0 = M` of the zero cone. -/
theorem mem_dualMonoid_bot (m : Fin n → ℤ) : m ∈ dualMonoid (⊥ : PointedCone ℝ (NR n)) := by
  rw [dualMonoid_bot]
  exact AddSubmonoid.mem_top m

/-- The map `k[M] → k(T_N)` of the torus `T_N = U_0 = Spec k[M]`. -/
def torusFF :
    AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))) →+*
      (affineToric k (⊥ : PointedCone ℝ (NR n))).functionField :=
  ((affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤
      (genericPoint (affineToric k (⊥ : PointedCone ℝ (NR n)))) trivial).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of
      (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))).inv.hom

/-- The map `k[M] → k(T_N)` is injective: `k(T_N)` is the fraction field of `k[M]`. -/
theorem torusFF_injective : Function.Injective (torusFF k (n := n)) := fun _ _ h =>
  RingEquiv.injective (Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (CommRingCat.of
    (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n))))))).symm
    (germ_injective_of_isIntegral (affineToric k (⊥ : PointedCone ℝ (NR n)))
      (genericPoint (affineToric k (⊥ : PointedCone ℝ (NR n)))) (U := ⊤) trivial h)

namespace Fan

variable (F : Fan n) (hF : F.cones.Nonempty)

/-- **The character `χ^m` of `m ∈ M` as a rational function on `X_Σ`**, through the torus chart. -/
def character (m : Fin n → ℤ) : FF (F.toNormalVariety k hF) :=
  haveI := F.isIntegral_toricVariety k hF
  (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).symm
    (torusFF k (single ⟨m, mem_dualMonoid_bot m⟩ 1))

/-- The characters are multiplicative: `χ^{m + m'} = χ^m χ^{m'}`. -/
theorem character_add (m m' : Fin n → ℤ) :
    F.character k hF (m + m') = F.character k hF m * F.character k hF m' := by
  have h : (single (⟨m + m', mem_dualMonoid_bot _⟩ : dualMonoid (⊥ : PointedCone ℝ (NR n)))
      (1 : k)) = single ⟨m, mem_dualMonoid_bot m⟩ 1 * single ⟨m', mem_dualMonoid_bot m'⟩ 1 := by
    rw [single_mul_single, mul_one]
    rfl
  simp only [character, h, map_mul]
  rfl

/-- A character is not zero. -/
theorem character_ne_zero (m : Fin n → ℤ) : F.character k hF m ≠ 0 := by
  have := F.isIntegral_toricVariety k hF
  intro h
  have h' : (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).symm
      (torusFF k (single ⟨m, mem_dualMonoid_bot m⟩ 1)) = 0 := h
  rw [map_eq_zero_iff _ (RingEquiv.injective _), map_eq_zero_iff _ (torusFF_injective k),
    single_eq_zero] at h'
  exact one_ne_zero h'

/-- **For a ray `ρ` and `m ∈ S_ρ`, the character of the chart `U_ρ` is the character `χ^m`.** The
torus chart is the chart `U_ρ` after the open immersion `T_N → U_ρ`. -/
theorem rayChar_eq_character (ρ : F.Ray) (m : dualMonoid ρ.1) :
    F.rayChar k ρ hF m = F.character k hF m := by
  have := F.isIntegral_toricVariety k hF
  let y : affineToric k ρ.1 := orbitPoint k (F.isFaceOf_latticeCone_generator ρ).le
  have h0 : stalkRingEquivOfIsOpenImmersion (F.toricChart k (F.rayCone ρ)) y
      (F.rayStalkHom k ρ (single m 1)) =
      (affineToric k ρ.1).presheaf.germ ⊤ y _root_.trivial ((Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid ρ.1)))).inv.hom (single m 1)) :=
    RingEquiv.apply_symm_apply _ _
  have h1 : functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.rayCone ρ))
      (F.rayChar k ρ hF m) =
      (affineToric k (F.rayCone ρ).1).presheaf.germ ⊤ (genericPoint (affineToric k (F.rayCone ρ).1))
        _root_.trivial ((Scheme.ΓSpecIso (CommRingCat.of
          (AddMonoidAlgebra k (dualMonoid (F.rayCone ρ).1)))).inv.hom (single m 1)) := by
    refine (functionFieldEquivOfIsOpenImmersion_algebraMap (F.toricChart k (F.rayCone ρ)) y
      (F.rayStalkHom k ρ (single m 1))).trans ?_
    rw [h0]
    have : Nonempty (⊤ : (affineToric k ρ.1).Opens) := ⟨⟨y, _root_.trivial⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ (U := ⊤) _root_.trivial _
  have h3 : (affineToricMap k (σ := (F.rayCone ρ).1) (τ := (F.torusCone hF).1) bot_le).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (F.rayCone ρ).1)))).inv.hom (single m 1)) =
      (Scheme.ΓSpecIso (CommRingCat.of
        (AddMonoidAlgebra k (dualMonoid (⊥ : PointedCone ℝ (NR n)))))).inv.hom
        (single ⟨m, mem_dualMonoid_bot _⟩ 1) := by
    have h2 := congrArg (fun φ => φ.hom (single m (1 : k)))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (dualMonoidMap k
        (bot_le : (⊥ : PointedCone ℝ (NR n)) ≤ ρ.1))))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      dualMonoidMap_single] at h2
    exact h2.symm
  have : IsOpenImmersion
      (affineToricMap k (σ := (F.rayCone ρ).1) (τ := (F.torusCone hF).1) bot_le) :=
    isOpenImmersion_affineToricMap k (F.rational _ (F.rays_subset ρ.2))
      (F.isFaceOf_of_le_of_mem (F.rays_subset ρ.2) (F.torusCone hF).2 bot_le) bot_le
  apply (functionFieldEquivOfIsOpenImmersion (F.toricChart k (F.torusCone hF))).injective
  refine (functionFieldEquivOfIsOpenImmersion_congr _
    (F.affineToricMap_toricChart k (τ := F.torusCone hF) (σ := F.rayCone ρ) bot_le).symm _).trans ?_
  refine (functionFieldEquivOfIsOpenImmersion_comp _ _ _).trans ?_
  refine (congrArg (functionFieldEquivOfIsOpenImmersion
    (affineToricMap k (σ := (F.rayCone ρ).1) (τ := (F.torusCone hF).1) bot_le)) h1).trans ?_
  refine (functionFieldEquivOfIsOpenImmersion_germ_top _ _).trans ?_
  refine (congrArg (fun s => (affineToric k (⊥ : PointedCone ℝ (NR n))).presheaf.germ ⊤
    (genericPoint (affineToric k (⊥ : PointedCone ℝ (NR n)))) _root_.trivial s) h3).trans ?_
  exact (RingEquiv.apply_symm_apply _ _).symm

/-- **The order of a character along `D_ρ`.** For each `m ∈ M`, the character `χ^m` vanishes to
order `⟨m, u_ρ⟩` along the prime divisor `D_ρ` of `X_Σ`. -/
theorem ordAt_character (ρ : F.Ray) (m : Fin n → ℤ) :
    ordAt (F.character k hF m) (F.rayDivisor k hF ρ) = m ⬝ᵥ F.generator ρ := by
  have hS := F.mem_dualMonoid_ray_iff ρ
  obtain ⟨c, hc⟩ := (F.isPrimitive_generator ρ).exists_dotProduct_eq_one
  obtain ⟨N, hN0⟩ : ∃ N : ℕ, -(m ⬝ᵥ F.generator ρ) ≤ N := ⟨_, Int.self_le_toNat _⟩
  have hN : (N • c) ⬝ᵥ F.generator ρ = N := by
    rw [smul_dotProduct, hc, nsmul_eq_mul, mul_one]
  have h1 : m + N • c ∈ dualMonoid ρ.1 := (hS _).mpr (by
    rw [add_dotProduct, hN]
    omega)
  have h2 : N • c ∈ dualMonoid ρ.1 := (hS _).mpr (by
    rw [hN]
    omega)
  have e1 : ordAt (F.character k hF (m + N • c)) (F.rayDivisor k hF ρ) =
      (m + N • c) ⬝ᵥ F.generator ρ :=
    (congrArg (fun φ => ordAt φ (F.rayDivisor k hF ρ))
      (F.rayChar_eq_character k hF ρ ⟨_, h1⟩)).symm.trans (F.ordAt_rayChar k ρ hF ⟨_, h1⟩)
  have e2 : ordAt (F.character k hF (N • c)) (F.rayDivisor k hF ρ) =
      (N • c) ⬝ᵥ F.generator ρ :=
    (congrArg (fun φ => ordAt φ (F.rayDivisor k hF ρ))
      (F.rayChar_eq_character k hF ρ ⟨_, h2⟩)).symm.trans (F.ordAt_rayChar k ρ hF ⟨_, h2⟩)
  have e3 : ordAt (F.character k hF (m + N • c)) (F.rayDivisor k hF ρ) =
      ordAt (F.character k hF m) (F.rayDivisor k hF ρ) +
        ordAt (F.character k hF (N • c)) (F.rayDivisor k hF ρ) := by
    rw [character_add]
    exact Scheme.ord_mul (F.character_ne_zero k hF m) (F.character_ne_zero k hF _)
  have e4 := add_dotProduct m (N • c) (F.generator ρ)
  rw [e1, e2] at e3
  omega

end Fan

end MinimalModel.Toric
